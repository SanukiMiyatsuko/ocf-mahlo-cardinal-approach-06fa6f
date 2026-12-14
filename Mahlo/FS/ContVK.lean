import Mahlo.FS.ContXi

/-! 基本列の連続性（続き）：族の閉包（`mahloVK`）の近似 `Ξ_m(pre ⊕ (P' # R[·]))` の、極限添字での連続性。
種 `P'` がある場合は、`R[·]` が高く（加数が全て `M_m` 以上）、種の区間 `[pre ⊕ R[ξ], pre ⊕ R[ξ] ⊕ P')`
の引数 `B` は種の閉包で `Ξ_m(B) < P'` になる。 -/

namespace MahloOCF.FS

open Tm

/-- 種つきの近似 `Ξ_m(pre ⊕ (P' # R[·]))` は、極限添字 `ξ` で連続（`R[·]` が `ξ` で連続なら） -/
theorem cont_app_seeded {m : Nat} {q P' B0 R σ : Tm} {pre rest : List Tm} {P : Option Tm}
    (G : XG m q P' pre rest R)
    (SP : SeedPack m q P' B0) (SF : SplitFr m q P' pre R) (hTB : Le (ofSummands (pre ++ [R])) B0)
    (hRi : Inv R) (hRS : R ≠ succM m)
    (hdom : (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).dom = .big σ)
    (F : FamBig m q P σ (fun ξ => (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw ξ))
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξσ : Lt ξ σ) (hRc : ContAt (fundBig R) ξ) :
    ∀ x, WNF x → Lt x (base ((SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw ξ)) →
      ∃ η, WNF η ∧ Lt η ξ ∧ Lt x ((SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw η) := by
  have hm := G.hm
  have hMF := G.hMF
  have hρ := G.ht
  have hqF := G.hqF
  have hSF := WNF.succM hm
  have hρM : Lt (.Xi m q) (.M m) := xi_lt_M q
  have hPF := G.hPF
  have hPM := G.hPM
  have hpreF := G.hpreF
  have hP0 := SP.P0
  have hPp : isPrincipal P' = true := by
    rcases G.hPp with h | h
    · exact absurd h hP0
    · exact h
  obtain ⟨hr, hσρ⟩ := app_xi_dom_big_inv hdom
  have hRd : dom R = .big σ := hr
  have hB := hRi.2 σ hRd
  have hRP := hB.props
  have hσF := hRP.σF
  have hσM : Lt σ (.M m) := lt_transY hσF hρ hMF hσρ hρM
  have hRF := G.hRF
  have hMR : Lt (.M m) R := by
    rcases le_of_not_ltY hRF hMF SF.hi with e | h
    · exfalso
      rw [← e, dom_M] at hRd
      cases hRd
      exact Lt.irrefl _ hσM
    · exact h
  have hqS : Le q (succM m) := le_of_ne_gtY hqF hSF hρ.xi.2.2.1
  have hRlt : Lt R (succM m) := by
    rcases le_transY hRF hqF hSF (le_of_mem_summands hqF G.hRq) hqS with e | h
    · exact absurd e hRS
    · exact h
  have hRhi := (high_fs_of_between hm hRF G.hRp hMR hRlt).2 σ hRd
  have hprehi : ∀ u, u ∈ pre → ¬ Lt u (.M m) := by
    intro u hu h
    have huW := G.hNT.1 u (List.mem_append_left _ hu)
    have hRu : Le R u := le_of_ne_gtY hRF huW.1 (nfl_append_ge G.hNT u hu R (by simp))
    exact SF.hi (lt_of_le_of_ltY hRF huW.1 hMF hRu h)
  have hxF : ∀ ζ, WNF ζ → Lt ζ σ → WNF (fundBig R ζ) := fun ζ hζ hζσ => hRP.nf ζ hζ hζσ
  have hLF : ∀ ζ, WNF ζ → Lt ζ σ → WNF (oadd (ofSummands pre) (fundBig R ζ)) :=
    fun ζ hζ hζσ => wnf_oadd hpreF (hxF ζ hζ hζσ)
  have hHhi : ∀ ζ, WNF ζ → Lt ζ σ → ∀ u, u ∈ summands (oadd (ofSummands pre) (fundBig R ζ)) →
      ¬ Lt u (.M m) := by
    intro ζ hζ hζσ u hu
    rw [summands_oadd_pre G.hNT (hxF ζ hζ hζσ) (hRP.lt ζ hζ hζσ)] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact hprehi u hu
    · exact (hRhi ζ hζ hζσ).1 u hu
  have hxaE : ∀ ζ, WNF ζ → Lt ζ σ →
      xa pre P' (fundBig R ζ) = oadd (oadd (ofSummands pre) (fundBig R ζ)) P' :=
    fun ζ hζ hζσ => xa_eq_high G.hNT (hxF ζ hζ hζσ) (hRP.lt ζ hζ hζσ) hPF hPp hPM hMF (hHhi ζ hζ hζσ)
  have hbig : ∀ ζ, WNF ζ → Lt ζ σ →
      (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw ζ =
        .Xi m (xa pre P' (fundBig R ζ)) := fun ζ hζ hζσ => app_xi_big hPF (hxF ζ hζ hζσ)
  have hy : ∀ η, WNF η → Lt η σ →
      (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw η =
        .Xi m (oadd (oadd (ofSummands pre) (fundBig R η)) P') := fun η hη hησ => by
    rw [hbig η hη hησ, hxaE η hη hησ]
  have h0σ : Lt .zero σ := F.pos
  have hW : ∀ ζ, WNF ζ → Lt ζ σ → WNF (.Xi m (xa pre P' (fundBig R ζ))) :=
    fun ζ hζ hζσ => G.big_wnf hB hσM hζ hζσ
  have hAF : ∀ η, WNF η → Lt η σ → WNF (oadd (oadd (ofSummands pre) (fundBig R η)) P') :=
    fun η hη hησ => by rw [← hxaE η hη hησ]; exact (hW η hη hησ).xi.2.1
  -- `P' < y_0`
  have hW0 := hW .zero WNF.zero h0σ
  have hPy0' : Lt P' (.Xi m (xa pre P' (fundBig R .zero))) :=
    coll_xi0 hW0 P' hPF
      ((G.parts (hxF .zero WNF.zero h0σ) (hRP.lt .zero WNF.zero h0σ) (xi_selfY hW0)).2.1) hPM
  have hy0e := hbig .zero WNF.zero h0σ
  have hy0F : WNF ((SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw .zero) := by
    rw [hy0e]; exact hW0
  have hPy0 : Lt P' ((SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw .zero) := by
    rw [hy0e]; exact hPy0'
  obtain ⟨hσP, hfrH⟩ := SF.big σ hRd hσρ
  have hcut := Cut.of_wnf hy0F
  -- `A_ξ ∈ C(A_ξ, y_0)`
  have hAC : inC (oadd (oadd (ofSummands pre) (fundBig R ξ)) P')
      (oadd (oadd (ofSummands pre) (fundBig R ξ)) P')
      ((SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw .zero) = true := by
    rw [← hxaE ξ hξ hξσ]
    have hbF : WNF (base σ) := wnf_base hσF hB.σreg
    have hσy0 := lt_of_le_of_ltY hσF hPF hy0F hσP hPy0
    exact inC_app_big G hB hξ hξσ (hRhi ξ hξ hξσ).2 hy0F (SP.qC G.hqC hqF hy0F hPy0)
      (fun _ => inC_of_lt_cut hcut _ hPF hPy0)
      (fun _ => inC_of_lt_cut hcut _ hbF (lt_transY hbF hσF hy0F (base_lt hσF hB.σreg) hσy0))
      (fun _ => inC_of_lt_cut hcut _ hξ (lt_transY hξ hσF hy0F hξσ hσy0))
  -- `pre ⊕ R[·]` は `ξ` で連続
  have hLc : ContAt (fun η => oadd (ofSummands pre) (fundBig R η)) ξ :=
    contAt_oadd hpreF hξ hlim
      (fun η hη hle => hxF η hη (lt_of_le_of_ltY hη hξ hσF hle hξσ))
      (fun ζ η hζ hη hζη hle => hRP.mono ζ η hζ hη hζη (lt_of_le_of_ltY hη hξ hσF hle hξσ)) hRc
  have hLξ := hLF ξ hξ hξσ
  have hAξ := hAF ξ hξ hξσ
  -- `A_ξ < B0`
  have hAB0 : Lt (oadd (oadd (ofSummands pre) (fundBig R ξ)) P') B0 := by
    rw [← hxaE ξ hξ hξσ]
    exact lt_of_lt_of_leY (G.hAF (hxF ξ hξ hξσ)) G.hTF SP.BF
      (G.hAT (hxF ξ hξ hξσ) (hRP.lt ξ hξ hξσ)) hTB
  have hseed : ∀ D, WNF (.Xi m D) → Le (oadd (ofSummands pre) (fundBig R ξ)) D →
      Lt D (oadd (oadd (ofSummands pre) (fundBig R ξ)) P') →
      Lt (.Xi m D) ((SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw .zero) := by
    intro D hD hLD hDA
    have hDF := hD.xi.2.1
    have hN : NFL (summands (oadd (ofSummands pre) (fundBig R ξ)) ++ summands P') :=
      nfl_high_low hLξ hPF hMF (hHhi ξ hξ hξσ) hPM
    obtain ⟨w, hDw, hwF, hwP⟩ := between_list hDF hPF hN
      (by rw [ofSummands_summands _ hLξ]; exact hLD)
      (by rw [ofSummands_append hN, ofSummands_summands _ hLξ, ofSummands_summands _ hPF]; exact hDA)
    have hwM : Lt w (.M m) := lt_transY hwF hPF hMF hwP hPM
    have hNw : NFL (summands (oadd (ofSummands pre) (fundBig R ξ)) ++ summands w) :=
      nfl_high_low hLξ hwF hMF (hHhi ξ hξ hξσ) hwM
    have hDe : D = oadd (oadd (ofSummands pre) (fundBig R ξ)) w := by
      rw [hDw, ofSummands_append hNw, ofSummands_summands _ hLξ, ofSummands_summands _ hwF]
    have hfr : ∀ f, f ∈ fr (.M m) D → Lt f P' := by
      intro f hf
      rw [hDe] at hf
      rcases fr_oadd_cases hLξ hwF hf with hf | hf
      · exact hfrH ξ hξ hξσ f hf
      · exact lt_of_le_of_ltY (fr_elem hwF hf).1 hwF hPF (fr_le_of_lt hMF w hwF hwM f hf) hwP
    have hDB : Lt D B0 := lt_transY hDF hAξ SP.BF hDA hAB0
    exact lt_transY hD hPF hy0F (SP.closed D hD hDB hfr) hPy0
  refine famXi_contG hm hρ F (A := fun η => oadd (oadd (ofSummands pre) (fundBig R η)) P')
    hy hAF hξ hlim hξσ hAC ?_
  intro D hXD hDA _
  have hDF := hXD.xi.2.1
  rcases triY hDF hLξ with h | e | h
  · obtain ⟨η, hη, hηξ, hDη⟩ := hLc D hDF h
    have hησ := lt_transY hη hξ hσF hηξ hξσ
    exact Or.inl ⟨η, hη, hηξ, lt_of_lt_of_leY hDF (hLF η hη hησ) (hAF η hη hησ) hDη
      (le_oadd_leftW (hLF η hη hησ) hPF)⟩
  · exact Or.inr (hseed D hXD (Or.inl e.symm) hDA)
  · exact Or.inr (hseed D hXD (Or.inr h) hDA)

/-- 族の閉包の項の連続性の結論の形 -/
def ContFam (S : SeqD) (ξ : Tm) : Prop :=
  ∀ x, WNF x → Lt x (base (S.bigRaw ξ)) → ∃ η, WNF η ∧ Lt η ξ ∧ Lt x (S.bigRaw η)

/-- 種なしの近似 `Ξ_m(pre ⊕ R[·])` は、極限添字 `ξ` で連続 -/
theorem cont_app_seedless {m : Nat} {q R σ : Tm} {pre rest : List Tm} {P : Option Tm}
    (G : XG m q .zero pre rest R) (hRi : Inv R)
    (hdom : (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq .zero .zero).dom = .big σ)
    (F : FamBig m q P σ (fun ξ => (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq .zero .zero).bigRaw ξ))
    (hfront : ∀ f, f ∈ fr (.M m) q →
      Lt f ((SeqD.app (.Xi m q) (.xi m) pre R (info R).seq .zero .zero).bigRaw .zero))
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξσ : Lt ξ σ) (hRc : ContAt (fundBig R) ξ) :
    ContFam (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq .zero .zero) ξ := by
  obtain ⟨hr, -⟩ := app_xi_dom_big_inv hdom
  have hRd : dom R = .big σ := hr
  have hB := hRi.2 σ hRd
  exact famXi_cont G hB F (fun η hη hησ => by
      rw [app_xi_big WNF.zero (hB.props.nf η hη hησ)]
      exact congrArg (Tm.Xi m) (xa_zero pre (hB.props.nf η hη hησ)))
    hfront hξ hlim hξσ hRc

/-- 列の 0 番目（正則項型の `app`）は `bigRaw 0` -/
theorem first_app_big {τ R P c σ : Tm} {g : Gen} {pre : List Tm} {r : SeqD}
    (hd : (SeqD.app τ g pre R r P c).dom = .big σ) :
    (SeqD.app τ g pre R r P c).first = (SeqD.app τ g pre R r P c).bigRaw .zero := by
  unfold SeqD.first; rw [hd]; dsimp only; rw [big_app_eq, limX_zero]

/-- `q` が後者の族の閉包の連続性 -/
theorem cont_vk_succ {m : Nat} {q σ : Tm} {P : Option Tm} (hρ : WNF (.Xi m q)) (hs : isSucc q = true)
    (hP : ∀ p, P = some p → WNF p ∧ Lt p (.Xi m q) ∧ isPrincipal p = true)
    (hPs : ∀ p, P = some p → ¬ ltB p (.Xi m (predT q)) = true →
      ∃ B, SeedPack m q p B ∧ Le q B ∧ ∀ pre R rest, XG m q p pre rest R → SplitFr m q p pre R)
    (hRc : ∀ R, R ∈ summands q → ∀ σ', dom R = .big σ' → ∀ ξ, WNF ξ → isLimIdx ξ = true → Lt ξ σ' →
      ContAt (fundBig R) ξ)
    (hdom : (mahloVK m q (info q).sums (.Xi m q) P).dom = .big σ)
    (F : FamBig m q P σ (fun ξ => (mahloVK m q (info q).sums (.Xi m q) P).bigRaw ξ))
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξσ : Lt ξ σ) :
    ContFam (mahloVK m q (info q).sums (.Xi m q) P) ξ := by
  obtain ⟨hm, hqF, hle, hqC⟩ := hρ.xi
  have hMF := WNF.M' hm
  have hSF := WNF.succM hm
  have hq0 : q ≠ .zero := by intro e; rw [e] at hs; cases hs
  have hρM : Lt (.Xi m q) (.M m) := xi_lt_M q
  have hpF := predT_WNF hqF hs
  have hpq := lt_predT hqF hs
  obtain ⟨ys, hys⟩ := summands_of_isSucc hs
  have hsp : summands (predT q) = ys := summands_predT hqF hys
  have hdl : (summands q).dropLast = ys := by rw [hys, List.dropLast_concat]
  have hyF := xi_pred_wnf hρ hs
  have hyρ := xi_pred_lt hρ hs
  have hqS : Le q (succM m) := le_of_ne_gtY hqF hSF hle
  obtain ⟨s, hs_def⟩ : ∃ s, s = maxO P (.Xi m (predT q)) := ⟨_, rfl⟩
  obtain ⟨hsF, -, -, -⟩ := maxO_spec (P := P) hyF (fun p hp => (hP p hp).1)
  rw [← hs_def] at hsF
  have hcase := maxO_cases (P := P) (x := .Xi m (predT q))
  rw [← hs_def] at hcase
  have hsρ : Lt s (.Xi m q) := by
    rcases hcase with e | ⟨p, hp, e, -⟩
    · rw [e]; exact hyρ
    · rw [e]; exact (hP p hp).2.1
  have hsp' : isPrincipal s = true := by
    rcases hcase with e | ⟨p, hp, e, -⟩
    · rw [e]; rfl
    · rw [e]; exact (hP p hp).2.2
  have hsM : Lt s (.M m) := lt_transY hsF hρ hMF hsρ hρM
  have hpred : pred q = predT q := rfl
  generalize hSd : mahloVK m q (info q).sums (.Xi m q) P = S at hdom F ⊢
  have hSe : S = match splitPosD (.Xi m q) (info q).sums.dropLast with
      | some (pre, R, r) =>
        match mkApp (.Xi m q) (.xi m) pre R r s .zero with
        | some sq => sq
        | none => .tower s
      | none => .tower s := by
    rw [← hSd]; unfold mahloVK
    rw [ite_eq_right hq0, ite_eq_left hs]
    simp only [hpred, ← hs_def]
    rfl
  cases hsplit : splitPosD (.Xi m q) (info q).sums.dropLast with
  | none =>
    rw [hsplit] at hSe; subst hSe
    exact absurd hdom (tower_dom_ne_big _ _)
  | some val =>
    obtain ⟨pre, R, r⟩ := val
    obtain ⟨rest, hsd, hr, hρR, hrest⟩ := splitPosD_spec hqF hρ hsplit
    subst hr
    have hsq : summands q = pre ++ R :: (rest ++ [one]) := by
      rw [hys, ← hdl, hsd]; simp
    have hRq : R ∈ summands q := by rw [hsq]; simp
    have hRW := summands_WNF q hqF R hRq
    have hsR : Lt s R := lt_of_lt_of_leY hsF hρ hRW.1 hsρ hρR
    rw [hsplit] at hSe
    simp only [mkApp_xi (ltB_iff.mpr hsR)] at hSe
    subst hSe
    have G : XG m q s pre (rest ++ [one]) R := ⟨hρ, hsq, hsF, hsR, hsM, Or.inr hsp'⟩
    have hRS : R ≠ succM m := by
      intro e
      have hRp : Le R (predT q) := le_of_mem_summands hpF (by rw [hsp, ← hdl, hsd]; simp)
      rw [e] at hRp
      exact not_lt_of_leY hqF hSF hqS (lt_of_le_of_ltY hSF hpF hqF hRp hpq)
    have hpsum : summands (predT q) = pre ++ R :: rest := by rw [hsp, ← hdl, hsd]
    obtain ⟨B, SP, SF, hTB⟩ : ∃ B, SeedPack m q s B ∧ SplitFr m q s pre R ∧
        Le (ofSummands (pre ++ [R])) B := by
      have G' := G
      rcases hcase with e | ⟨p, hp, e, hnl⟩
      · rw [e] at G' ⊢
        have hW0 : predT q ≠ .zero := by
          intro e0; rw [e0] at hpsum; simp [summands] at hpsum
        refine ⟨_, seedPack_xi_pred hρ hs, (seedHull_xi_pred hρ hs hW0).splitFr G' (inv_of R hRW.1), ?_⟩
        have hN : NFL ((pre ++ [R]) ++ rest) := by
          rw [show (pre ++ [R]) ++ rest = pre ++ R :: rest by simp, ← hpsum]; exact nfl_summands hpF
        have := le_ofSummands_prefix hN
        rwa [show (pre ++ [R]) ++ rest = pre ++ R :: rest by simp, ← hpsum,
          ofSummands_summands _ hpF] at this
      · obtain ⟨B, SP, hqB, hSF⟩ := hPs p hp hnl
        rw [e] at G' ⊢
        exact ⟨B, SP, hSF pre R (rest ++ [one]) G', le_transY G.hTF hqF SP.BF G.hTq hqB⟩
    obtain ⟨hr, -⟩ := app_xi_dom_big_inv hdom
    exact cont_app_seeded G SP SF hTB (inv_of R hRW.1) hRS hdom F hξ hlim hξσ
      (hRc R hRq σ hr ξ hξ hlim hξσ)

/-- `q` が極限の族の閉包の連続性 -/
theorem cont_vk_lim {m : Nat} {q σ : Tm} {P : Option Tm} (hρ : WNF (.Xi m q))
    (hq0 : q ≠ .zero) (hs : ¬ isSucc q = true)
    (hP : ∀ p, P = some p → WNF p ∧ Lt p (.Xi m q) ∧ isPrincipal p = true)
    (hfr : ∀ f, f ∈ fr (.M m) q → ∃ p, P = some p ∧ Le f p)
    (hPeq : ∀ p, P = some p → (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .zero).first = p → dom (lastT (info q).sums) = .omega)
    (hPgt : ∀ p, P = some p → ¬ ltB p (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .zero).first = true →
      (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
        .zero .zero).first ≠ p → ∃ B, SeedPack m q p B ∧ Le q B ∧
          ∀ pre R rest, XG m q p pre rest R → (∀ u, u ∈ rest → Le u p) → R ≠ succM m →
            SplitFr m q p pre R)
    (hRc : ∀ R, R ∈ summands q → ∀ σ', dom R = .big σ' → ∀ ξ, WNF ξ → isLimIdx ξ = true → Lt ξ σ' →
      ContAt (fundBig R) ξ)
    (hdom : (mahloVK m q (info q).sums (.Xi m q) P).dom = .big σ)
    (F : FamBig m q P σ (fun ξ => (mahloVK m q (info q).sums (.Xi m q) P).bigRaw ξ))
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξσ : Lt ξ σ) :
    ContFam (mahloVK m q (info q).sums (.Xi m q) P) ξ := by
  obtain ⟨hm, hqF, hle, hqC⟩ := hρ.xi
  have hMF := WNF.M' hm
  have hSF := WNF.succM hm
  have hρM : Lt (.Xi m q) (.M m) := xi_lt_M q
  have hqS : Le q (succM m) := le_of_ne_gtY hqF hSF hle
  have hne := summands_ne_nil hq0
  obtain ⟨R, hRdef⟩ : ∃ R, (summands q).getLast hne = R := ⟨_, rfl⟩
  have hpre : preT (info q).sums = (summands q).dropLast := preT_info q
  have hlast : lastT (info q).sums = R := by
    rw [lastT_info, List.getLast?_eq_some_getLast hne, hRdef]; rfl
  have hlastS : lastS (info q).sums = (info R).seq := by rw [lastS_coh (coh_sums q), hlast]
  have hsq : summands q = (summands q).dropLast ++ [R] := by
    rw [← hRdef]; exact (List.dropLast_concat_getLast hne).symm
  have hRq : R ∈ summands q := by rw [← hRdef]; exact List.getLast_mem hne
  have hRW := summands_WNF q hqF R hRq
  have hR0 : R ≠ .zero := by intro e; rw [e] at hRW; cases hRW.2
  have G0 : XG m q .zero (summands q).dropLast [] R :=
    ⟨hρ, hsq, WNF.zero, zero_lt hR0, zero_lt (by intro e; cases e), Or.inl rfl⟩
  have hqRS : ∀ R', R' ∈ summands q → R' = succM m → q = succM m := by
    intro R' hR'q e
    have hRle : Le R' q := le_of_mem_summands hqF hR'q
    rw [e] at hRle
    exact le_antisymmY hqF hSF hqS hRle
  simp only [hpre, hlast, hlastS] at hPeq hPgt
  generalize hSd : mahloVK m q (info q).sums (.Xi m q) P = S at hdom F ⊢
  have hS0 := hSd.symm
  unfold mahloVK at hS0
  rw [ite_eq_right hq0, ite_eq_right hs] at hS0
  simp only [hpre, hlast, hlastS] at hS0
  -- 種なしの近似
  have seedless : (∀ f, f ∈ fr (.M m) q →
      Lt f (SeqD.app (.Xi m q) (.xi m) (summands q).dropLast R (info R).seq .zero .zero).first) →
      S = SeqD.app (.Xi m q) (.xi m) (summands q).dropLast R (info R).seq .zero .zero →
      ContFam S ξ := by
    intro hfront hSe
    subst hSe
    obtain ⟨hr, -⟩ := app_xi_dom_big_inv hdom
    rw [first_app_big hdom] at hfront
    exact cont_app_seedless G0 (inv_of R hRW.1) hdom F hfront hξ hlim hξσ (hRc R hRq σ hr ξ hξ hlim hξσ)
  cases P with
  | none =>
    exact seedless (fun f hf => by obtain ⟨p, hp, -⟩ := hfr f hf; cases hp) hS0
  | some p =>
    obtain ⟨hpF, hpρ, hpp⟩ := hP p rfl
    dsimp only at hS0
    have hfront : ∀ f, f ∈ fr (.M m) q → Le f p := fun f hf => by
      obtain ⟨p', hp', hfp⟩ := hfr f hf; cases hp'; exact hfp
    by_cases h1 : ltB p (SeqD.app (.Xi m q) (.xi m) (summands q).dropLast R (info R).seq .zero .zero).first
      = true
    · rw [ite_eq_left h1] at hS0
      have hSe := hS0
      subst hS0
      have hfW : WNF (SeqD.app (.Xi m q) (.xi m) (summands q).dropLast R (info R).seq .zero .zero).first := by
        rw [first_app_big hdom]; exact F.F .zero WNF.zero F.pos
      exact seedless (fun f hf => lt_of_le_of_ltY (fr_elem hqF hf).1 hpF hfW (hfront f hf) (ltB_iff.mp h1))
        hSe
    rw [ite_eq_right h1] at hS0
    by_cases h2 : (SeqD.app (.Xi m q) (.xi m) (summands q).dropLast R (info R).seq .zero .zero).first = p
    · exfalso
      rw [ite_eq_left h2] at hS0
      subst hS0
      have hr : (info R).seq.dom = .omega := hPeq p rfl h2
      rw [app_shift_dom hr] at hdom; cases hdom
    rw [ite_eq_right h2] at hS0
    obtain ⟨B, SP, hqB, hSF⟩ := hPgt p rfl h1 h2
    cases hsg : splitGtD p (info q).sums with
    | none =>
      rw [hsg] at hS0; subst hS0
      exact absurd hdom (tower_dom_ne_big _ _)
    | some val =>
      obtain ⟨pre', R', r'⟩ := val
      obtain ⟨rest, hsq', hr', hpR', hrest'⟩ := splitGtD_spec hqF hpF hsg
      subst hr'
      have hR'q : R' ∈ summands q := by rw [hsq']; simp
      have hR'W := summands_WNF q hqF R' hR'q
      rw [hsg] at hS0
      simp only [mkApp_xi (ltB_iff.mpr hpR')] at hS0
      subst hS0
      have G : XG m q p pre' rest R' :=
        ⟨hρ, hsq', hpF, hpR', lt_transY hpF hρ hMF hpρ hρM, Or.inr hpp⟩
      have hTB : Le (ofSummands (pre' ++ [R'])) B := le_transY G.hTF hqF SP.BF G.hTq hqB
      by_cases hRS : R' = succM m
      · exfalso
        have hqS' := hqRS R' hR'q hRS
        subst hRS
        have hsum : summands q = [succM m] := by rw [hqS']; rfl
        have hpre0 : pre' = [] := by
          rw [hsum] at hsq'
          cases pre' with
          | nil => rfl
          | cons a l => simp at hsq'
        subst hpre0
        subst hqS'
        rw [app_S_dom hm hρ] at hdom; cases hdom
      · obtain ⟨hr, -⟩ := app_xi_dom_big_inv hdom
        exact cont_app_seeded G SP (hSF pre' R' rest G hrest' hRS) hTB (inv_of R' hR'W.1) hRS hdom F
          hξ hlim hξσ (hRc R' hR'q σ hr ξ hξ hlim hξσ)

/-- 族の閉包の連続性（種の性質を仮定して） -/
theorem cont_mahloVK {m : Nat} {q σ : Tm} {P : Option Tm} (hρ : WNF (.Xi m q))
    (hP : ∀ p, P = some p → WNF p ∧ Lt p (.Xi m q) ∧ isPrincipal p = true)
    (hfr : ∀ f, f ∈ fr (.M m) q → ∃ p, P = some p ∧ Le f p)
    (hPs : isSucc q = true → ∀ p, P = some p → ¬ ltB p (.Xi m (predT q)) = true →
      ∃ B, SeedPack m q p B ∧ Le q B ∧ ∀ pre R rest, XG m q p pre rest R → SplitFr m q p pre R)
    (hPeq : q ≠ .zero → ¬ isSucc q = true → ∀ p, P = some p → (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .zero).first = p → dom (lastT (info q).sums) = .omega)
    (hPgt : q ≠ .zero → ¬ isSucc q = true → ∀ p, P = some p →
      ¬ ltB p (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums)
        (lastS (info q).sums) .zero .zero).first = true →
      (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums)
        .zero .zero).first ≠ p → ∃ B, SeedPack m q p B ∧ Le q B ∧
          ∀ pre R rest, XG m q p pre rest R → (∀ u, u ∈ rest → Le u p) → R ≠ succM m →
            SplitFr m q p pre R)
    (hRc : ∀ R, R ∈ summands q → ∀ σ', dom R = .big σ' → ∀ ξ, WNF ξ → isLimIdx ξ = true → Lt ξ σ' →
      ContAt (fundBig R) ξ)
    (hdom : (mahloVK m q (info q).sums (.Xi m q) P).dom = .big σ)
    (F : FamBig m q P σ (fun ξ => (mahloVK m q (info q).sums (.Xi m q) P).bigRaw ξ))
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξσ : Lt ξ σ) :
    ContAt (mahloVK m q (info q).sums (.Xi m q) P).big ξ := by
  have hc : ContFam (mahloVK m q (info q).sums (.Xi m q) P) ξ := by
    by_cases hq0 : q = .zero
    · subst hq0
      unfold mahloVK at hdom
      rw [ite_eq_left rfl] at hdom
      exact absurd hdom (tower_dom_ne_big _ _)
    by_cases hs : isSucc q = true
    · exact cont_vk_succ hρ hs hP (hPs hs) hRc hdom F hξ hlim hξσ
    · exact cont_vk_lim hρ hq0 hs hP hfr (hPeq hq0 hs) (hPgt hq0 hs) hRc hdom F hξ hlim hξσ
  have hσF := F.σF
  have hl := (isLimIdx_iff ξ).mp hlim
  intro x hx hlt
  obtain ⟨A, hA⟩ := F.xi ξ
  have hA' : (mahloVK m q (info q).sums (.Xi m q) P).bigRaw ξ = .Xi m A := hA
  rw [mahloVK_big hdom ξ, hA', limX_xi_lim hlim, ← hA'] at hlt
  obtain ⟨η, hη, hηξ, hxη⟩ := hc x hx hlt
  have hsF := succT_WNF hη
  have hsξ := succT_lt_lim hη hξ hηξ hl
  have hsσ := lt_transY hsF hξ hσF hsξ hξσ
  refine ⟨succT η, hsF, hsξ, ?_⟩
  rw [mahloVK_big hdom, limX_of_not_lim (isLimIdx_succT η)]
  exact lt_transY hx (F.F η hη (lt_transY hη hξ hσF hηξ hξσ)) (F.F _ hsF hsσ) hxη
    (F.mono η (succT η) hη hsF (lt_succT η) hsσ)

end MahloOCF.FS
/-- info: 'MahloOCF.FS.cont_mahloVK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.FS.cont_mahloVK
