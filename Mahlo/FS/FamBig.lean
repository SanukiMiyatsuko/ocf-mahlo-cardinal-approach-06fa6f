import Mahlo.FS.FamVK

/-! 目標の族 `Ξ_m(q)` の閉包（`mahloVK`）の、共終数が正則項 `σ`（`σ < Ξ_m(q)`）の列の仕様 `FamBig`。

分ける加数 `R` の共終数が `σ` のとき、列は `y_ξ = Ξ_m(pre ⊕ (P' # R[ξ]))`（`ξ < σ`）で、`ξ` が極限なら
その始点 `Ψ_{Ξ_m(A_ξ)}(A_ξ+1)`（`η < ξ` の `y_η` の上限。`mahloVK_big`・`limX`）。仕様 `FamBig` は始点に置き換える
前の値 `bigRaw` について述べる。単調性には
`σ` の始点が列の下にあることが要り、`R[ξ] ∈ C(A_ξ, y_ξ)` の始点の証人（`BigInv.bw`、`M_m` 未満）から出す
（`famBig_xa`）。 -/

namespace MahloOCF.FS

open Tm

/-- `Ξ_m(q)` の族の閉包の、共終数 `σ` の列の性質（種 `P`） -/
structure FamBig (m : Nat) (q : Tm) (P : Option Tm) (σ : Tm) (y : Tm → Tm) : Prop where
  σF : WNF σ
  σreg : IsRegY σ
  σρ : Lt σ (.Xi m q)
  σsub : σ ∈ subs q
  σC : ∀ g d, Cut d → inC q g d = true → inC σ g d = true
  F : ∀ ξ, WNF ξ → Lt ξ σ → WNF (y ξ)
  xi : ∀ ξ, ∃ A, y ξ = .Xi m A
  mono : ∀ ξ η, WNF ξ → WNF η → Lt ξ η → Lt η σ → Lt (y ξ) (y η)
  ltρ : ∀ ξ, WNF ξ → Lt ξ σ → Lt (y ξ) (.Xi m q)
  seed : ∀ p, P = some p → Lt p (y .zero)
  bot : Lt (floorLev m) (y .zero)
  ge : ∀ ξ, WNF ξ → Lt ξ σ → Lt ξ (y ξ)
  blt : ∀ ξ, WNF ξ → Lt ξ σ → Lt (base σ) (y ξ)
  clo : ∀ c ξ, WNF (.Xi m c) → Lt (.Xi m c) (.Xi m q) → Lt c q → WNF ξ → Lt .zero ξ → Lt ξ σ →
    (∀ f, f ∈ lfr σ c → Lt f ξ) → (∀ w, w ∈ fr (.M m) c → Lt w (y ξ)) → Lt (.Xi m c) (y ξ)
  ub : ∀ g d ξ, WNF g → g ≠ .zero → Cut d → WNF ξ → Lt ξ σ → inC (base σ) g d = true →
    inC (.Xi m q) g d = true → ¬ Lt (.Xi m q) d → (∀ p, P = some p → inC p g d = true) →
    inC ξ g d = true → inC (y ξ) g d = true
  lo : ∀ g d ξ, Cut d → WNF ξ → Lt ξ σ → inC (y ξ) g d = true → inC ξ g d = true
  ub2 : ∀ g d ξ η, WNF g → g ≠ .zero → Cut d → WNF ξ → WNF η → Lt ξ η → Lt η σ →
    (inC (base σ) g d = true ∨ Le (base σ) ξ) → inC ξ g d = true → inC (y η) g d = true →
    inC (y ξ) g d = true
  bw : ∀ g d ξ L, Cut d → WNF ξ → Lt ξ σ → WNF L → Lt σ L → inC (y ξ) g d = true →
    ∃ u, WNF u ∧ inC u g d = true ∧ Le (base σ) u ∧ Lt u L
  /-- 引数も単調 -/
  amono : ∀ ξ η A B, WNF ξ → WNF η → Lt ξ η → Lt η σ → y ξ = .Xi m A → y η = .Xi m B → Lt A B
  /-- 前の項は後の項の始点未満 -/
  K : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Lt η σ → Lt (y ζ) (base (y η))
  /-- 始点以下の添字の項が `C(g, d)` に入れば、`σ` の始点も入る -/
  bC : ∀ g d ξ, WNF g → g ≠ .zero → Cut d → WNF ξ → Lt ξ σ → Le ξ (base σ) →
    inC (y ξ) g d = true → inC (base σ) g d = true

namespace FamBig

variable {m : Nat} {q σ : Tm} {P : Option Tm} {y : Tm → Tm}

theorem pos (F : FamBig m q P σ y) : Lt .zero σ := by
  refine zero_lt (fun e => ?_)
  have h := F.σreg
  rw [e] at h
  rcases h with h | ⟨c, h, -⟩ | ⟨n, h⟩ | ⟨n, p, h⟩ <;> cases h

theorem prin (F : FamBig m q P σ y) (ξ : Tm) : isPrincipal (y ξ) = true := by
  obtain ⟨A, hA⟩ := F.xi ξ; rw [hA]; rfl

theorem ne_zero (F : FamBig m q P σ y) (ξ : Tm) : y ξ ≠ .zero := by
  obtain ⟨A, hA⟩ := F.xi ξ; rw [hA]; intro e; cases e

theorem OF (F : FamBig m q P σ y) (ξ : Tm) : IsOF (y ξ) := by
  obtain ⟨A, hA⟩ := F.xi ξ; rw [hA]; exact Or.inl ⟨_, _, rfl⟩

theorem le0 (F : FamBig m q P σ y) {ξ : Tm} (hξ : WNF ξ) (hξσ : Lt ξ σ) : Le (y .zero) (y ξ) := by
  by_cases h0 : ξ = .zero
  · rw [h0]; exact Or.inl rfl
  · exact Or.inr (F.mono .zero ξ WNF.zero hξ (zero_lt h0) hξσ)

end FamBig

/-! ### 近似 `Ξ_m(pre ⊕ (P' # R[ξ]))` の列 -/

theorem app_xi_big_dom {τ R P' σ : Tm} {m : Nat} {pre : List Tm} {r : SeqD} (hr : r.dom = .big σ)
    (hστ : Lt σ τ) : (SeqD.app τ (.xi m) pre R r P' .zero).dom = .big σ := by
  simp only [SeqD.dom, hr, ltB_iff.mpr hστ, ↓reduceIte]

theorem app_xi_big {τ R P' : Tm} {m : Nat} {pre : List Tm} {r : SeqD} (hP' : WNF P') {ξ : Tm}
    (hx : WNF (r.big ξ)) :
    (SeqD.app τ (.xi m) pre R r P' .zero).bigRaw ξ = .Xi m (xa pre P' (r.big ξ)) := by
  simp only [SeqD.bigRaw, Gen.ap]
  rw [combine_xi m pre hP' hx]

theorem app_xi_big_zero {τ R P' : Tm} {m : Nat} {pre : List Tm} {r : SeqD} (hP' : WNF P')
    (hx : WNF (r.big .zero)) :
    (SeqD.app τ (.xi m) pre R r P' .zero).big .zero = .Xi m (xa pre P' (r.big .zero)) := by
  rw [big_app_eq, limX_zero]; exact app_xi_big hP' hx

/-- `R[ξ] ∈ C(pre ⊕ (P' # R[ξ]), M_m)`（`R` の共終数 `σ < M_m`） -/
theorem XG.big_inCM {m : Nat} {q P' R σ : Tm} {pre rest : List Tm} (G : XG m q P' pre rest R)
    (hRi : BigInv R σ) (hσM : Lt σ (.M m)) {ξ : Tm} (hξ : WNF ξ) (hξσ : Lt ξ σ) :
    inC (fundBig R ξ) (xa pre P' (fundBig R ξ)) (.M m) = true := by
  have hRP := hRi.props
  have hσF := hRP.σF
  have hxF := hRP.nf ξ hξ hξσ
  by_cases h0 : fundBig R ξ = .zero
  · rw [h0]; exact inC_zero _ _
  have hcut := Cut.of_wnf G.hMF
  have hbF := wnf_base hσF hRi.σreg
  have hRC := G.pre_inC hxF (fun v hv hne hlt => hRi.gapP G.hRp ξ v hξ hξσ hv hne hlt)
    (hRi.pos ξ hξ hξσ) G.hqC R (by simp)
  exact hRi.ub _ _ ξ (G.hAF hxF) (G.xa0 hxF h0) hcut hξ hξσ
    (inC_of_lt_cut hcut _ hbF (lt_transY hbF hσF G.hMF (base_lt hσF hRi.σreg) hσM)) hRC
    (inC_of_lt_cut hcut _ hξ (lt_transY hξ hσF G.hMF hξσ hσM))

/-- 近似 `Ξ_m(pre ⊕ (P' # R[ξ]))` は標準形 -/
theorem XG.big_wnf {m : Nat} {q P' R σ : Tm} {pre rest : List Tm} (G : XG m q P' pre rest R)
    (hRi : BigInv R σ) (hσM : Lt σ (.M m)) {ξ : Tm} (hξ : WNF ξ) (hξσ : Lt ξ σ) :
    WNF (.Xi m (xa pre P' (fundBig R ξ))) :=
  G.nf (hRi.props.nf ξ hξ hξσ) (hRi.props.lt ξ hξ hξσ)
    (fun v hv hne hlt => hRi.gapP G.hRp ξ v hξ hξσ hv hne hlt) (hRi.pos ξ hξ hξσ)
    (G.big_inCM hRi hσM hξ hξσ)

/-- `R` の共終数が `σ < Ξ_m(q)` のときの近似 `Ξ_m(pre ⊕ (P' # R[ξ]))` の族の列 -/
theorem famBig_xa {m : Nat} {q P' R σ : Tm} {pre rest : List Tm} {P : Option Tm}
    (G : XG m q P' pre rest R) (hRi : BigInv R σ) (hσρ : Lt σ (.Xi m q))
    (hPρ : Lt P' (.Xi m q))
    (hP'ub : ∀ g d, WNF g → g ≠ .zero → Cut d → inC (.Xi m q) g d = true → ¬ Lt (.Xi m q) d →
      (∀ p, P = some p → inC p g d = true) → inC P' g d = true)
    (hrest : ∀ c, WNF (.Xi m c) → Lt (.Xi m c) (.Xi m q) → Lt c q →
      ¬ Lt c (ofSummands (pre ++ [R])) →
        Le (.Xi m c) P' ∨ Lt (.Xi m c) (.Xi m (xa pre P' (fundBig R .zero))))
    (hseed : ∀ p, P = some p → (WNF p ∧ Le p P') ∨ Lt p (.Xi m (xa pre P' (fundBig R .zero)))) :
    FamBig m q P σ (fun ξ => .Xi m (xa pre P' (fundBig R ξ))) := by
  have hMF := G.hMF
  have hqF := G.hqF
  have hρ := G.ht
  have hPF := G.hPF
  have hpreF := G.hpreF
  have hRP := hRi.props
  have hσF := hRP.σF
  have hσ0 := hRP.pos
  have hρM : Lt (.Xi m q) (.M m) := xi_lt_M q
  have hσM : Lt σ (.M m) := lt_transY hσF hρ hMF hσρ hρM
  have hbF := wnf_base hσF hRi.σreg
  have hbσ := base_lt hσF hRi.σreg
  have hxF : ∀ ξ, WNF ξ → Lt ξ σ → WNF (fundBig R ξ) := hRP.nf
  have hxR : ∀ ξ, WNF ξ → Lt ξ σ → Lt (fundBig R ξ) R := hRP.lt
  have hAF : ∀ ξ, WNF ξ → Lt ξ σ → WNF (xa pre P' (fundBig R ξ)) := fun ξ hξ hξσ =>
    G.hAF (hxF ξ hξ hξσ)
  have hyF : ∀ ξ, WNF ξ → Lt ξ σ → WNF (.Xi m (xa pre P' (fundBig R ξ))) := fun ξ hξ hξσ =>
    G.big_wnf hRi hσM hξ hξσ
  have hy0F := hyF .zero WNF.zero hσ0
  -- `R[ξ] ∈ C(A_ξ, y_ξ)`
  have hxCy : ∀ ξ, WNF ξ → Lt ξ σ →
      inC (fundBig R ξ) (xa pre P' (fundBig R ξ)) (.Xi m (xa pre P' (fundBig R ξ))) = true :=
    fun ξ hξ hξσ => (G.parts (hxF ξ hξ hξσ) (hxR ξ hξ hξσ) (xi_selfY (hyF ξ hξ hξσ))).2.2
  -- `ξ < y_ξ`
  have hge : ∀ ξ, WNF ξ → Lt ξ σ → Lt ξ (.Xi m (xa pre P' (fundBig R ξ))) := by
    intro ξ hξ hξσ
    have h1 := hRi.lo _ _ ξ (Cut.of_wnf (hyF ξ hξ hξσ)) hξ hξσ (hxCy ξ hξ hξσ)
    exact coll_xi0 (hyF ξ hξ hξσ) ξ hξ h1 (lt_transY hξ hσF hMF hξσ hσM)
  -- 種は近似未満
  have hP'y : ∀ ξ, WNF ξ → Lt ξ σ → Lt P' (.Xi m (xa pre P' (fundBig R ξ))) := fun ξ hξ hξσ =>
    G.seed_lt (hxF ξ hξ hξσ) (hxR ξ hξ hξσ) (hyF ξ hξ hξσ)
  -- `σ` の始点は近似未満（`R[ξ] ∈ C(A_ξ, y_ξ)` の始点の証人は `M_m` 未満なので `y_ξ` 未満）
  have hby : ∀ ξ, WNF ξ → Lt ξ σ → Lt (base σ) (.Xi m (xa pre P' (fundBig R ξ))) := by
    intro ξ hξ hξσ
    obtain ⟨u, huF, huC, hbu, huM⟩ := hRi.bw _ _ ξ (.M m) (Cut.of_wnf (hyF ξ hξ hξσ)) hξ hξσ hMF hσM
      (hxCy ξ hξ hξσ)
    exact lt_of_le_of_ltY hbF huF (hyF ξ hξ hξσ) hbu (coll_xi0 (hyF ξ hξ hξσ) u huF huC huM)
  -- 単調
  have hym : ∀ ξ η, WNF ξ → WNF η → Lt ξ η → Lt η σ →
      Lt (.Xi m (xa pre P' (fundBig R ξ))) (.Xi m (xa pre P' (fundBig R η))) := by
    intro ξ η hξ hη hξη hησ
    have hξσ := lt_transY hξ hη hσF hξη hησ
    have hyη := hyF η hη hησ
    have hcut := Cut.of_wnf hyη
    have hx0 : fundBig R η ≠ .zero := by
      intro e
      have h := hRP.mono ξ η hξ hη hξη hησ
      rw [e] at h; exact not_lt_zero _ h
    have hC := hRi.ub2 _ _ ξ η (hAF η hη hησ) (G.xa0 (hxF η hη hησ) hx0) hcut hξ hη hξη hησ
      (Or.inl (inC_of_lt_cut hcut _ hbF (hby η hη hησ)))
      (inC_of_lt_cut hcut _ hξ (lt_transY hξ hη hyη hξη (hge η hη hησ))) (hxCy η hη hησ)
    exact G.lt2 (hxF ξ hξ hξσ) (hxF η hη hησ) (hxR η hη hησ) (hRP.mono ξ η hξ hη hξη hησ) hyη hC
  have hle0 : ∀ ξ, WNF ξ → Lt ξ σ →
      Le (.Xi m (xa pre P' (fundBig R .zero))) (.Xi m (xa pre P' (fundBig R ξ))) := by
    intro ξ hξ hξσ
    by_cases h0 : ξ = .zero
    · rw [h0]; exact Or.inl rfl
    · exact Or.inr (hym .zero ξ WNF.zero hξ (zero_lt h0) hξσ)
  -- 前の項は後の項の始点未満
  have hK : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Lt η σ →
      Lt (.Xi m (xa pre P' (fundBig R ζ))) (base (.Xi m (xa pre P' (fundBig R η)))) := by
    intro ζ η hζ hη hζη hησ
    have hζσ := lt_transY hζ hη hσF hζη hησ
    have hyη := hyF η hη hησ
    have hAηF := hAF η hη hησ
    have hBF : WNF (.Psi (.Xi m (xa pre P' (fundBig R η))) (sc (xa pre P' (fundBig R η)))) :=
      wnf_base_xi hyη
    show Lt _ (.Psi (.Xi m (xa pre P' (fundBig R η))) (sc (xa pre P' (fundBig R η))))
    have hcut := Cut.of_wnf hBF
    have hAC0 := ((baseOf_xi_iff m _ _).mp (base_selfY hBF)).2
    have hAC : inC (xa pre P' (fundBig R η)) (sc (xa pre P' (fundBig R η)))
        (.Psi (.Xi m (xa pre P' (fundBig R η))) (sc (xa pre P' (fundBig R η)))) = true :=
      inC_mono _ _ _ _ _ hAC0 (fun _ _ h => h)
        (fun v hv h => lt_transY (hAηF.of_mem_subs hv) hAηF (succT_WNF hAηF) h (lt_succT _))
    obtain ⟨hpre, hP'C, hxC⟩ := G.parts (hxF η hη hησ) (hxR η hη hησ) hAC
    have hηC := hRi.lo _ _ η hcut hη hησ hxC
    have hηB := coll_psiY hBF hη hηC (hge η hη hησ)
    have hsF := succT_WNF hAηF
    -- `ζ'`（`ζ' < η`）の基本列の項が `C` に入る場合
    have hcl : ∀ ζ', WNF ζ' → Lt ζ' η →
        (inC (base σ) (sc (xa pre P' (fundBig R η)))
          (.Psi (.Xi m (xa pre P' (fundBig R η))) (sc (xa pre P' (fundBig R η)))) = true ∨
          Le (base σ) ζ') →
        Lt (.Xi m (xa pre P' (fundBig R ζ')))
          (.Psi (.Xi m (xa pre P' (fundBig R η))) (sc (xa pre P' (fundBig R η)))) := by
      intro ζ' hζ' hζ'η hb
      have hζ'σ := lt_transY hζ' hη hσF hζ'η hησ
      have hζ'C := inC_of_lt_cut hcut (sc (xa pre P' (fundBig R η))) hζ'
        (lt_transY hζ' hη hBF hζ'η hηB)
      have hx'C := hRi.ub2 _ _ ζ' η hsF (succT_ne_zero _) hcut hζ' hη hζ'η hησ hb hζ'C hxC
      have hA'C := G.inC_A (hxF ζ' hζ' hζ'σ) hpre hP'C hx'C
      have hAA := G.hAmono (hxF ζ' hζ' hζ'σ) (hxF η hη hησ) (hRP.mono ζ' η hζ' hη hζ'η hησ)
      have hyC : inC (.Xi m (xa pre P' (fundBig R ζ'))) (sc (xa pre P' (fundBig R η)))
          (.Psi (.Xi m (xa pre P' (fundBig R η))) (sc (xa pre P' (fundBig R η)))) = true :=
        inC_xi_iff.mpr (Or.inr ⟨hA'C, lt_transY (hAF ζ' hζ' hζ'σ) hAηF hsF hAA (lt_succT _)⟩)
      exact coll_psiY hBF (hyF ζ' hζ' hζ'σ) hyC (hym ζ' η hζ' hη hζ'η hησ)
    rcases triY hζ hbF with hzb | e | h
    rotate_left
    · exact hcl ζ hζ hζη (Or.inr (Or.inl e.symm))
    · exact hcl ζ hζ hζη (Or.inr (Or.inr h))
    by_cases hbη : Lt (base σ) η
    · exact lt_transY (hyF ζ hζ hζσ) (hyF _ hbF (lt_transY hbF hη hσF hbη hησ)) hBF
        (hym ζ _ hζ hbF hzb (lt_transY hbF hη hσF hbη hησ))
        (hcl _ hbF hbη (Or.inr (Or.inl rfl)))
    · exact hcl ζ hζ hζη (Or.inl (hRi.bC _ _ η hsF (succT_ne_zero _) hcut hη hησ
        (le_of_not_ltY hbF hη hbη) hxC))
  have hRCρ : inC R q (.Xi m q) = true := G.pre_inCρ R (by simp)
  have hcutρ := Cut.of_wnf hρ
  have hxCρ : ∀ ξ, WNF ξ → Lt ξ σ → inC (fundBig R ξ) q (.Xi m q) = true := fun ξ hξ hξσ =>
    hRi.ub q _ ξ hqF G.hq0 hcutρ hξ hξσ
      (inC_of_lt_cut hcutρ _ hbF (lt_transY hbF hσF hρ hbσ hσρ)) hRCρ
      (inC_of_lt_cut hcutρ _ hξ (lt_transY hξ hσF hρ hξσ hσρ))
  refine {
    σF := hσF
    σreg := hRi.σreg
    σρ := hσρ
    σsub := subs_trans (mem_subs_of_mem_summands G.hRq) hRi.σsub
    σC := fun g d hd hqC => hRi.σC g d hd (inC_of_mem_summands hqF hqC G.hRq)
    F := hyF
    xi := fun ξ => ⟨_, rfl⟩
    mono := hym
    ltρ := fun ξ hξ hξσ => G.ltρ (hxF ξ hξ hξσ) (hxR ξ hξ hξσ) (hxCρ ξ hξ hξσ)
      (inC_of_lt_cut hcutρ _ hPF hPρ)
    seed := fun p hp => (hseed p hp).elim
      (fun h => lt_of_le_of_ltY h.1 hPF hy0F h.2 (hP'y .zero WNF.zero hσ0)) id
    bot := floorLev_lt_xi hy0F
    ge := hge
    blt := hby
    clo := fun c ξ hc hcρ hcq hξ hξ0 hξσ hlfr hfr => ?_
    ub := fun g d ξ hg hg0 hd hξ hξσ hbC hρC hρd hPC hξC => ?_
    lo := fun g d ξ hd hξ hξσ hC => ?_
    ub2 := fun g d ξ η hg hg0 hd hξ hη hξη hησ hbC hξC hC => ?_
    bw := fun g d ξ L hd hξ hξσ hL hσL hC => ?_
    amono := fun ξ η A B hξ hη hξη hησ hA hB => by
      cases hA; cases hB
      exact G.hAmono (hxF ξ hξ (lt_transY hξ hη hσF hξη hησ)) (hxF η hη hησ)
        (hRP.mono ξ η hξ hη hξη hησ)
    K := hK
    bC := fun g d ξ hg hg0 hd hξ hξσ hξb hC => by
      by_cases hlt : Lt (.Xi m (xa pre P' (fundBig R ξ))) d
      · exact inC_of_lt_cut hd g hbF (hd _ _ hbF (hyF ξ hξ hξσ) (hby ξ hξ hξσ) hlt)
      rcases inC_xi_iff.mp hC with h1 | ⟨hAC, -⟩
      · exact absurd h1 hlt
      exact hRi.bC g d ξ hg hg0 hd hξ hξσ hξb (G.parts (hxF ξ hξ hξσ) (hxR ξ hξ hξσ) hAC).2.2 }
  · -- 族について閉じている
    have hcF := hc.xi.2.1
    have hyξ := hyF ξ hξ hξσ
    have hxξ := hxF ξ hξ hξσ
    have hx0 : fundBig R ξ ≠ .zero := by
      intro e
      have h := hRi.ge ξ hξ hξσ
      rw [e] at h
      rcases h with e' | h
      · rw [e'] at hξ0; exact Lt.irrefl _ hξ0
      · exact not_lt_zero _ h
    have hy0 : nsum P' (fundBig R ξ) ≠ .zero := by
      intro e
      have h1 := le_nsum_right hPF hxξ
      rw [e] at h1
      rcases h1 with e' | h1
      · exact hx0 e'
      · exact not_lt_zero _ h1
    by_cases hcT : Lt c (ofSummands (pre ++ [R]))
    · rcases lt_split G.hTF G.hsT hcF hcT with hle | ⟨c', hc', hc'0, hc'R, hsc, hce⟩
      · exact xi_step hc hyξ
          (lt_of_le_of_ltY hcF hpreF (hAF ξ hξ hξσ) hle (lt_oadd_left hpreF (G.hyF hxξ) hy0)) hfr
      · have h1 : Lt c' (fundBig R ξ) := hRi.lclo c' ξ hc' hc'R hξ hξ0 hξσ (fun f hf => by
          obtain ⟨g, hg, hfg⟩ := lfr_suffix hσF pre hcF hc' hc'0 hsc hf
          exact lt_of_le_of_ltY (hc'.of_mem_subs (lfr_spec hf).1) (hcF.of_mem_subs (lfr_spec hg).1)
            hξ hfg (hlfr g hg))
        refine xi_step hc hyξ ?_ hfr
        rw [hce]
        exact oadd_lt_oadd hpreF hc' (G.hyF hxξ)
          (lt_of_lt_of_leY hc' hxξ (G.hyF hxξ) h1 (le_nsum_right hPF hxξ))
    · rcases hrest c hc hcρ hcq hcT with h | h
      · exact lt_of_le_of_ltY hc hPF hyξ h (hP'y ξ hξ hξσ)
      · exact lt_of_lt_of_leY hc hy0F hyξ h (hle0 ξ hξ hξσ)
  · -- 上界
    by_cases hlt : Lt (.Xi m (xa pre P' (fundBig R ξ))) d
    · exact inC_of_lt_node (Or.inl ⟨_, _, rfl⟩) hlt
    rcases inC_xi_iff.mp hρC with h1 | ⟨hqC, hqg⟩
    · exact absurd h1 hρd
    have hRC := inC_of_mem_summands hqF hqC G.hRq
    have hxC := hRi.ub g d ξ hg hg0 hd hξ hξσ hbC hRC hξC
    refine inC_xi_iff.mpr (Or.inr ⟨G.inC_A (hxF ξ hξ hξσ) (fun s hs => ?_)
      (hP'ub g d hg hg0 hd hρC hρd hPC) hxC,
      lt_transY (hAF ξ hξ hξσ) hqF hg (G.hAq (hxF ξ hξ hξσ) (hxR ξ hξ hξσ)) hqg⟩)
    exact inC_of_mem_summands hqF hqC (G.hpreq hs)
  · -- 添字は列の項の成分
    by_cases hlt : Lt (.Xi m (xa pre P' (fundBig R ξ))) d
    · exact inC_of_lt_cut hd g hξ (hd _ _ hξ (hyF ξ hξ hξσ) (hge ξ hξ hξσ) hlt)
    rcases inC_xi_iff.mp hC with h1 | ⟨hAC, -⟩
    · exact absurd h1 hlt
    exact hRi.lo g d ξ hd hξ hξσ (G.parts (hxF ξ hξ hξσ) (hxR ξ hξ hξσ) hAC).2.2
  · -- 2 点の上界
    have hξσ := lt_transY hξ hη hσF hξη hησ
    by_cases hlt : Lt (.Xi m (xa pre P' (fundBig R η))) d
    · exact inC_of_lt_cut hd g (hyF ξ hξ hξσ) (hd _ _ (hyF ξ hξ hξσ) (hyF η hη hησ)
        (hym ξ η hξ hη hξη hησ) hlt)
    rcases inC_xi_iff.mp hC with h1 | ⟨hAC, hAg⟩
    · exact absurd h1 hlt
    obtain ⟨hpre, hP'C, hxC⟩ := G.parts (hxF η hη hησ) (hxR η hη hησ) hAC
    exact inC_xi_iff.mpr (Or.inr ⟨G.inC_A (hxF ξ hξ hξσ) hpre hP'C
      (hRi.ub2 g d ξ η hg hg0 hd hξ hη hξη hησ hbC hξC hxC),
      lt_transY (hAF ξ hξ hξσ) (hAF η hη hησ) hg
        (G.hAmono (hxF ξ hξ hξσ) (hxF η hη hησ) (hRP.mono ξ η hξ hη hξη hησ)) hAg⟩)
  · -- 始点の証人
    by_cases hlt : Lt (.Xi m (xa pre P' (fundBig R ξ))) d
    · exact ⟨base σ, hbF, inC_of_lt_cut hd g hbF (hd _ _ hbF (hyF ξ hξ hξσ) (hby ξ hξ hξσ) hlt),
        Or.inl rfl, lt_transY hbF hσF hL hbσ hσL⟩
    rcases inC_xi_iff.mp hC with h1 | ⟨hAC, -⟩
    · exact absurd h1 hlt
    exact hRi.bw g d ξ L hd hξ hξσ hL hσL (G.parts (hxF ξ hξ hξσ) (hxR ξ hξ hξσ) hAC).2.2

/-- 添字が `σ` 未満で一致する列に移す -/
theorem FamBig.congr {m : Nat} {q σ : Tm} {P : Option Tm} {y y' : Tm → Tm} (F : FamBig m q P σ y)
    (he : ∀ ξ, WNF ξ → Lt ξ σ → y' ξ = y ξ) (hxi : ∀ ξ, ∃ A, y' ξ = .Xi m A) :
    FamBig m q P σ y' := by
  have h0 := he .zero WNF.zero F.pos
  have hlt : ∀ {ξ η}, WNF ξ → WNF η → Lt ξ η → Lt η σ → Lt ξ σ := fun hξ hη hξη hησ =>
    lt_transY hξ hη F.σF hξη hησ
  refine {
    σF := F.σF
    σreg := F.σreg
    σρ := F.σρ
    σsub := F.σsub
    σC := F.σC
    F := fun ξ hξ hξσ => by rw [he ξ hξ hξσ]; exact F.F ξ hξ hξσ
    xi := hxi
    mono := fun ξ η hξ hη hξη hησ => by
      rw [he ξ hξ (hlt hξ hη hξη hησ), he η hη hησ]; exact F.mono ξ η hξ hη hξη hησ
    ltρ := fun ξ hξ hξσ => by rw [he ξ hξ hξσ]; exact F.ltρ ξ hξ hξσ
    seed := fun p hp => by rw [h0]; exact F.seed p hp
    bot := by rw [h0]; exact F.bot
    ge := fun ξ hξ hξσ => by rw [he ξ hξ hξσ]; exact F.ge ξ hξ hξσ
    blt := fun ξ hξ hξσ => by rw [he ξ hξ hξσ]; exact F.blt ξ hξ hξσ
    clo := fun c ξ hc hcρ hcq hξ hξ0 hξσ hlfr hfr => by
      rw [he ξ hξ hξσ] at hfr ⊢; exact F.clo c ξ hc hcρ hcq hξ hξ0 hξσ hlfr hfr
    ub := fun g d ξ hg hg0 hd hξ hξσ hbC hρC hρd hPC hξC => by
      rw [he ξ hξ hξσ]; exact F.ub g d ξ hg hg0 hd hξ hξσ hbC hρC hρd hPC hξC
    lo := fun g d ξ hd hξ hξσ hC => by
      rw [he ξ hξ hξσ] at hC; exact F.lo g d ξ hd hξ hξσ hC
    ub2 := fun g d ξ η hg hg0 hd hξ hη hξη hησ hbC hξC hC => by
      rw [he η hη hησ] at hC
      rw [he ξ hξ (hlt hξ hη hξη hησ)]
      exact F.ub2 g d ξ η hg hg0 hd hξ hη hξη hησ hbC hξC hC
    bw := fun g d ξ L hd hξ hξσ hL hσL hC => by
      rw [he ξ hξ hξσ] at hC; exact F.bw g d ξ L hd hξ hξσ hL hσL hC
    amono := fun ξ η A B hξ hη hξη hησ hA hB => by
      rw [he ξ hξ (hlt hξ hη hξη hησ)] at hA; rw [he η hη hησ] at hB
      exact F.amono ξ η A B hξ hη hξη hησ hA hB
    K := fun ζ η hζ hη hζη hησ => by
      rw [he ζ hζ (hlt hζ hη hζη hησ), he η hη hησ]; exact F.K ζ η hζ hη hζη hησ
    bC := fun g d ξ hg hg0 hd hξ hξσ hξb hC => by
      rw [he ξ hξ hξσ] at hC; exact F.bC g d ξ hg hg0 hd hξ hξσ hξb hC }

/-! ### `mahloVK` の分岐 -/

theorem app_xi_dom_big_inv {τ R P' σ : Tm} {m : Nat} {pre : List Tm} {r : SeqD}
    (h : (SeqD.app τ (.xi m) pre R r P' .zero).dom = .big σ) : r.dom = .big σ ∧ Lt σ τ := by
  cases hr : r.dom with
  | big σ' =>
    simp only [SeqD.dom, hr] at h
    cases hlt : ltB σ' τ with
    | true =>
      simp only [hlt, ↓reduceIte, Cof.big.injEq] at h
      subst h
      exact ⟨rfl, ltB_iff.mp hlt⟩
    | false => simp [hlt] at h
  | _ => simp [SeqD.dom, hr] at h

theorem tower_dom_ne_big (G σ : Tm) : (SeqD.tower G).dom ≠ .big σ := by
  simp [SeqD.dom]

/-- 加数 `R` での近似 `app` の、共終数が正則項 `σ` の列 -/
theorem famBig_app {m : Nat} {q P' R σ : Tm} {pre rest : List Tm} {P : Option Tm}
    (G : XG m q P' pre rest R) (hRi : Inv R)
    (hdom : (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).dom = .big σ)
    (hPρ : Lt P' (.Xi m q))
    (hP'ub : ∀ g d, WNF g → g ≠ .zero → Cut d → inC (.Xi m q) g d = true → ¬ Lt (.Xi m q) d →
      (∀ p, P = some p → inC p g d = true) → inC P' g d = true)
    (hrest : ∀ c, WNF (.Xi m c) → Lt (.Xi m c) (.Xi m q) → Lt c q →
      ¬ Lt c (ofSummands (pre ++ [R])) → Le (.Xi m c) P')
    (hseed : ∀ p, P = some p →
      (WNF p ∧ Le p P') ∨ Lt p (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).first) :
    FamBig m q P σ (fun ξ => (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).bigRaw ξ) := by
  obtain ⟨hr, hσρ⟩ := app_xi_dom_big_inv hdom
  have hRd : dom R = .big σ := hr
  have hB := hRi.2 σ hRd
  have hfirst : (SeqD.app (.Xi m q) (.xi m) pre R (info R).seq P' .zero).first =
      .Xi m (xa pre P' (fundBig R .zero)) := by
    unfold SeqD.first; rw [hdom]
    exact app_xi_big_zero G.hPF (hB.props.nf .zero WNF.zero hB.props.pos)
  have F := famBig_xa (P := P) G hB hσρ hPρ hP'ub
    (fun c h1 h2 h3 h4 => Or.inl (hrest c h1 h2 h3 h4))
    (fun p hp => (hseed p hp).imp id (fun h => by rw [hfirst] at h; exact h))
  exact F.congr (fun ξ hξ hξσ => app_xi_big G.hPF (hB.props.nf ξ hξ hξσ)) (fun ξ => ⟨_, rfl⟩)

/-! #### `q = q' + 1` -/

theorem famBig_vk_succ {m : Nat} {q σ : Tm} {P : Option Tm} (hρ : WNF (.Xi m q)) (hs : isSucc q = true)
    (hRinv : ∀ R, R ∈ summands q → Inv R)
    (hP : ∀ p, P = some p → WNF p ∧ Lt p (.Xi m q) ∧ isPrincipal p = true)
    (hdom : (mahloVK m q (info q).sums (.Xi m q) P).dom = .big σ) :
    FamBig m q P σ (fun ξ => (mahloVK m q (info q).sums (.Xi m q) P).bigRaw ξ) := by
  obtain ⟨hm, hqF, hle, hqC⟩ := hρ.xi
  have hMF := WNF.M' hm
  have hq0 : q ≠ .zero := by intro e; rw [e] at hs; cases hs
  have hρM : Lt (.Xi m q) (.M m) := xi_lt_M q
  have hpF := predT_WNF hqF hs
  have hpq := lt_predT hqF hs
  obtain ⟨ys, hys⟩ := summands_of_isSucc hs
  have hsp : summands (predT q) = ys := summands_predT hqF hys
  have hdl : (summands q).dropLast = ys := by rw [hys, List.dropLast_concat]
  have hyF := xi_pred_wnf hρ hs
  have hyρ := xi_pred_lt hρ hs
  obtain ⟨s, hs_def⟩ : ∃ s, s = maxO P (.Xi m (predT q)) := ⟨_, rfl⟩
  obtain ⟨hsF, hys', hPs, hcase⟩ := maxO_spec (P := P) hyF (fun p hp => (hP p hp).1)
  rw [← hs_def] at hsF hys' hPs hcase
  have hsρ : Lt s (.Xi m q) := by
    rcases hcase with e | ⟨p, hp, e⟩
    · rw [e]; exact hyρ
    · rw [e]; exact (hP p hp).2.1
  have hsp' : isPrincipal s = true := by
    rcases hcase with e | ⟨p, hp, e⟩
    · rw [e]; rfl
    · rw [e]; exact (hP p hp).2.2
  have hsM : Lt s (.M m) := lt_transY hsF hρ hMF hsρ hρM
  have hsC : ∀ g d, WNF g → g ≠ .zero → Cut d → inC (.Xi m q) g d = true → ¬ Lt (.Xi m q) d →
      (∀ p, P = some p → inC p g d = true) → inC s g d = true := by
    intro g d hg _ _ hρC hρd hPC
    rcases hcase with e | ⟨p, hp, e⟩
    · rw [e]
      rcases inC_xi_iff.mp hρC with h1 | ⟨hqC', hqg⟩
      · exact absurd h1 hρd
      refine inC_xi_iff.mpr (Or.inr ⟨(inC_iff_summandsW hpF).mpr (fun u hu => ?_),
        lt_transY hpF hqF hg hpq hqg⟩)
      rw [hsp] at hu
      exact inC_of_mem_summands hqF hqC' (by rw [hys]; exact List.mem_append_left _ hu)
    · rw [e]; exact hPC p hp
  have hcl : ∀ c, WNF (.Xi m c) → Lt c q →
      (Lt c (predT q) → inC c (predT q) (.Xi m (predT q)) = true) → Le (.Xi m c) s := by
    intro c hc hcq hcC
    have hcF := hc.xi.2.1
    refine le_transY hc hyF hsF ?_ hys'
    rcases le_pred_of_lt_succ hqF hs hcF hcq with e | hlt
    · rw [e]; exact Or.inl rfl
    · exact Or.inr ((lt_xi_xi0 (Lt.ne hlt)).mpr (Or.inl ⟨hlt, hcC hlt⟩))
  have hpred : pred q = predT q := rfl
  unfold mahloVK at hdom ⊢
  rw [ite_eq_right hq0, ite_eq_left hs] at hdom ⊢
  simp only [hpred, ← hs_def] at hdom ⊢
  cases hsplit : splitPosD (.Xi m q) (info q).sums.dropLast with
  | none =>
    simp only [hsplit] at hdom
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
    simp only [hsplit, mkApp_xi (ltB_iff.mpr hsR)] at hdom ⊢
    have hRi := hRinv R hRq
    have G : XG m q s pre (rest ++ [one]) R :=
      ⟨hρ, hsq, hsF, hsR, hsM, Or.inr hsp'⟩
    have hpsum : summands (predT q) = pre ++ R :: rest := by rw [hsp, ← hdl, hsd]
    have hrest' : ∀ c, WNF (.Xi m c) → Lt (.Xi m c) (.Xi m q) → Lt c q →
        ¬ Lt c (ofSummands (pre ++ [R])) → Le (.Xi m c) s := by
      intro c hc _ hcq hcT
      have hcF := hc.xi.2.1
      refine hcl c hc hcq (fun hlt => ?_)
      have h1 : cmpList (summands c) (pre ++ [R]) ≠ .lt := by
        intro h; apply hcT; unfold Lt; rw [cmp_eq, G.hsT]; exact h
      have h2 : cmpList (summands c) (pre ++ R :: (rest ++ [one])) = .lt := by
        have := hcq; unfold Lt at this; rw [cmp_eq, hsq] at this; exact this
      obtain ⟨l', hl'⟩ := prefix_of_between pre R (rest ++ [one]) (summands c) G.hN.1
        (nfl_summands hcF).1 h1 h2
      have hcp : summands c = (pre ++ [R]) ++ l' := by rw [hl']; simp
      have hpp : summands (predT q) = (pre ++ [R]) ++ rest := by rw [hpsum]; simp
      have htl := tail_le_of_lt hcF hpF hcp hpp hlt
      refine (inC_iff_summandsW hcF).mpr (fun u hu => ?_)
      rw [hcp] at hu
      rcases List.mem_append.mp hu with hu | hu
      · exact inC_of_mem_summands hpF (xi_selfY hyF) (by rw [hpp]; exact List.mem_append_left _ hu)
      · obtain ⟨v, hv, huv⟩ := htl u hu
        have hvp : v ∈ summands (predT q) := by rw [hpp]; exact List.mem_append_right _ hv
        have hvF := (summands_WNF _ hpF v hvp).1
        have huF := (summands_WNF c hcF u (by rw [hcp]; exact List.mem_append_right _ hu)).1
        have hvy : Lt v (.Xi m (predT q)) := coll_xi0 hyF v hvF
          (inC_of_mem_summands hpF (xi_selfY hyF) hvp) (lt_transY hvF hρ hMF (hrest v hv) hρM)
        exact inC_of_lt_cut (Cut.of_wnf hyF) _ huF (lt_of_le_of_ltY huF hvF hyF huv hvy)
    exact famBig_app G hRi hdom hsρ hsC hrest'
      (fun p hp => Or.inl ⟨(hP p hp).1, hPs p hp⟩)

/-! #### `q` 極限 -/

theorem famBig_vk_lim {m : Nat} {q σ : Tm} {P : Option Tm} (hρ : WNF (.Xi m q))
    (hq0 : q ≠ .zero) (hs : ¬ isSucc q = true)
    (hRinv : ∀ R, R ∈ summands q → Inv R)
    (hP : ∀ p, P = some p → WNF p ∧ Lt p (.Xi m q) ∧ isPrincipal p = true)
    (hSeed : ∀ p, P = some p → ¬ ltB p (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .zero).first = true →
      (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .zero).first ≠ p → SeedHyp m q p)
    (hB5 : ∀ p, P = some p → (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .zero).first = p → dom (lastT (info q).sums) = .omega)
    (hdom : (mahloVK m q (info q).sums (.Xi m q) P).dom = .big σ) :
    FamBig m q P σ (fun ξ => (mahloVK m q (info q).sums (.Xi m q) P).bigRaw ξ) := by
  obtain ⟨hm, hqF, hle, hqC⟩ := hρ.xi
  have hMF := WNF.M' hm
  have hρM : Lt (.Xi m q) (.M m) := xi_lt_M q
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
  have hRi := hRinv R hRq
  have h0ρ : Lt .zero (.Xi m q) := zero_lt (by intro e; cases e)
  have hTq : ofSummands ((summands q).dropLast ++ [R]) = q := by
    rw [← hsq]; exact ofSummands_summands q hqF
  have hrest0 : ∀ c, WNF (.Xi m c) → Lt (.Xi m c) (.Xi m q) → Lt c q →
      ¬ Lt c (ofSummands ((summands q).dropLast ++ [R])) → Le (.Xi m c) .zero := by
    intro c _ _ hcq hcT
    rw [hTq] at hcT
    exact absurd hcq hcT
  unfold mahloVK at hdom ⊢
  rw [ite_eq_right hq0, ite_eq_right hs] at hdom ⊢
  simp only [hpre, hlast, hlastS] at hdom ⊢
  cases P with
  | none =>
    exact famBig_app G0 hRi hdom h0ρ (fun _ _ _ _ _ _ _ _ => inC_zero _ _) hrest0
      (fun p hp => nomatch hp)
  | some p =>
    obtain ⟨hpF, hpρ, hpp⟩ := hP p rfl
    dsimp only at hdom ⊢
    by_cases h1 : ltB p (SeqD.app (.Xi m q) (.xi m) (summands q).dropLast R (info R).seq .zero .zero).first
      = true
    · rw [ite_eq_left h1] at hdom ⊢
      exact famBig_app G0 hRi hdom h0ρ (fun _ _ _ _ _ _ _ _ => inC_zero _ _) hrest0
        (fun p' hp' => by cases hp'; exact Or.inr (ltB_iff.mp h1))
    rw [ite_eq_right h1] at hdom ⊢
    by_cases h2 : (SeqD.app (.Xi m q) (.xi m) (summands q).dropLast R (info R).seq .zero .zero).first = p
    · -- 列を一つずらす：`R` の列は `ω` 型
      exfalso
      rw [ite_eq_left h2] at hdom
      have hRd : dom R = .omega := by
        have := hB5 p rfl (by rw [hpre, hlast, hlastS]; exact h2)
        rwa [hlast] at this
      have hr : (info R).seq.dom = .omega := hRd
      have hd' : (SeqD.app (.Xi m q) (.xi m) (summands q).dropLast R (.shift (info R).seq) .zero .zero).dom
          = .omega := by simp only [SeqD.dom, hr]
      rw [hd'] at hdom; cases hdom
    rw [ite_eq_right h2] at hdom ⊢
    have hSp : SeedHyp m q p :=
      hSeed p rfl (by rw [hpre, hlast, hlastS]; exact h1) (by rw [hpre, hlast, hlastS]; exact h2)
    cases hsg : splitGtD p (info q).sums with
    | none =>
      simp only [hsg] at hdom
      exact absurd hdom (tower_dom_ne_big _ _)
    | some val =>
      obtain ⟨pre, R', r'⟩ := val
      obtain ⟨rest, hsq', hr', hpR', hrest'⟩ := splitGtD_spec hqF hpF hsg
      subst hr'
      have hR'q : R' ∈ summands q := by rw [hsq']; simp
      simp only [hsg, mkApp_xi (ltB_iff.mpr hpR')] at hdom ⊢
      have G : XG m q p pre rest R' :=
        ⟨hρ, hsq', hpF, hpR', lt_transY hpF hρ hMF hpρ hρM, Or.inr hpp⟩
      exact famBig_app G (hRinv R' hR'q) hdom hpρ (fun g d _ _ _ _ _ hPC => hPC p rfl)
        (fun c h1 h2 h3 h4 => hSp (pre ++ [R']) rest (by rw [hsq']; simp) hrest' c h1 h2 h3 h4)
        (fun p' hp' => by cases hp'; exact Or.inl ⟨hpF, Or.inl rfl⟩)

/-! ### まとめ -/

/-- 族の閉包 `mahloVK m q qs Ξ_m(q) P` の、共終数が正則項 `σ` の列の仕様 -/
theorem famBig_mahloVK {m : Nat} {q σ : Tm} {P : Option Tm} (hρ : WNF (.Xi m q))
    (hRinv : ∀ R, R ∈ summands q → Inv R)
    (hP : ∀ p, P = some p → WNF p ∧ Lt p (.Xi m q) ∧ isPrincipal p = true)
    (hSeed : ∀ p, P = some p → ¬ ltB p (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .zero).first = true →
      (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums) (lastS (info q).sums) .zero .zero).first ≠ p → SeedHyp m q p)
    (hB5 : ∀ p, P = some p → (SeqD.app (.Xi m q) (.xi m) (preT (info q).sums) (lastT (info q).sums)
      (lastS (info q).sums) .zero .zero).first = p → dom (lastT (info q).sums) = .omega)
    (hdom : (mahloVK m q (info q).sums (.Xi m q) P).dom = .big σ) :
    FamBig m q P σ (fun ξ => (mahloVK m q (info q).sums (.Xi m q) P).bigRaw ξ) := by
  by_cases hq0 : q = .zero
  · subst hq0
    unfold mahloVK at hdom
    rw [ite_eq_left rfl] at hdom
    exact absurd hdom (tower_dom_ne_big _ _)
  by_cases hs : isSucc q = true
  · exact famBig_vk_succ hρ hs hRinv hP hdom
  · exact famBig_vk_lim hρ hq0 hs hRinv hP hSeed hB5 hdom

/-! ### `mahloVK` の値と調整の前の値 -/

theorem mkApp_app {ceil : Tm} {g : Gen} {pre : List Tm} {R : Tm} {r : SeqD} {P c : Tm} {sq : SeqD}
    (h : mkApp ceil g pre R r P c = some sq) :
    ∃ τ g' pre' R' r' P' c', sq = .app τ g' pre' R' r' P' c' := by
  unfold mkApp at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact ⟨_, _, _, _, _, _, _, rfl⟩)

theorem isApp_big_eq {s : SeqD} (h : ∃ τ g pre R r P c, s = .app τ g pre R r P c) (ξ : Tm) :
    s.big ξ = limX ξ (s.bigRaw ξ) := by
  obtain ⟨τ, g, pre, R, r, P, c, rfl⟩ := h; exact big_app_eq _ _ _ _ _ _ _ _

theorem mahloVK_shape (m : Nat) (q : Tm) (qs : DL) (ceil : Tm) (P : Option Tm) :
    (∃ τ g pre R r P' c, mahloVK m q qs ceil P = .app τ g pre R r P' c) ∨
      ∃ G, mahloVK m q qs ceil P = .tower G := by
  unfold mahloVK
  split
  · exact Or.inr ⟨_, rfl⟩
  split
  · simp only
    split
    · split
      · exact Or.inl (mkApp_app ‹_›)
      · exact Or.inr ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · simp only
    split
    · exact Or.inl ⟨_, _, _, _, _, _, _, rfl⟩
    · split
      · exact Or.inl ⟨_, _, _, _, _, _, _, rfl⟩
      split
      · exact Or.inl ⟨_, _, _, _, _, _, _, rfl⟩
      split
      · split
        · exact Or.inl (mkApp_app ‹_›)
        · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩

theorem mahloVK_big {m : Nat} {q : Tm} {qs : DL} {ceil : Tm} {P : Option Tm} {σ : Tm}
    (hdom : (mahloVK m q qs ceil P).dom = .big σ) (ξ : Tm) :
    (mahloVK m q qs ceil P).big ξ = limX ξ ((mahloVK m q qs ceil P).bigRaw ξ) := by
  rcases mahloVK_shape m q qs ceil P with h | ⟨G, h⟩
  · exact isApp_big_eq h ξ
  · rw [h] at hdom; exact absurd hdom (tower_dom_ne_big _ _)

/-! ### 極限添字で始点に置き換えた族の列 -/

/-- 後者でない `η`（`1 < η`）未満の有限個の元の上に、`η` 未満の正の項がある -/
theorem exists_above_lim {η : Tm} (hηF : WNF η) (h1 : Lt one η) (hns : ¬ isSucc η = true) :
    ∀ l : List Tm, (∀ f, f ∈ l → WNF f ∧ Lt f η) →
      ∃ ξ, WNF ξ ∧ Lt .zero ξ ∧ Lt ξ η ∧ ∀ f, f ∈ l → Lt f ξ
  | [], _ => ⟨one, WNF.one, zero_lt (by intro e; cases e), h1, fun f hf => by cases hf⟩
  | a :: l, h => by
    obtain ⟨ξ, hξ, hξ0, hξη, hl⟩ :=
      exists_above_lim hηF h1 hns l (fun f hf => h f (List.mem_cons_of_mem _ hf))
    obtain ⟨haF, haη⟩ := h a List.mem_cons_self
    have hμ : ∃ μ, WNF μ ∧ Lt μ η ∧ Le a μ ∧ Le ξ μ := by
      rcases triY haF hξ with h1 | e | h1
      · exact ⟨ξ, hξ, hξη, Or.inr h1, Or.inl rfl⟩
      · exact ⟨ξ, hξ, hξη, Or.inl e, Or.inl rfl⟩
      · exact ⟨a, haF, haη, Or.inl rfl, Or.inr h1⟩
    obtain ⟨μ, hμF, hμη, haμ, hξμ⟩ := hμ
    have hsF := succT_WNF hμF
    have hμs := lt_succT μ
    refine ⟨succT μ, hsF, lt_transY WNF.zero hμF hsF (lt_of_lt_of_leY WNF.zero hξ hμF hξ0 hξμ) hμs,
      succT_lt_of_not_succ hμF hηF hns hμη, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact lt_of_le_of_ltY haF hμF hsF haμ hμs
    · have hfF := (h f (List.mem_cons_of_mem _ hf)).1
      exact lt_transY hfF hμF hsF (lt_of_lt_of_leY hfF hξ hμF (hl f hf) hξμ) hμs

theorem isLimIdx_succT (ξ : Tm) : isLimIdx (succT ξ) = false := by
  simp [isLimIdx, isSucc_succT]

/-- 族の列の不変量から、極限添字で始点 `Ψ_{Ξ_m(A)}(A+1)` に置き換えた列の不変量 -/
theorem BigInvF.limX_fam {m : Nat} {q σ t : Tm} {P : Option Tm} {y : Tm → Tm} (ht : WNF t)
    (H : BigInvF t σ y) (F : FamBig m q P σ y) : BigInvF t σ (fun ξ => limX ξ (y ξ)) := by
  have hP := H.props
  have hσF := hP.σF
  have hσ0 := hP.pos
  have hbF := wnf_base hσF H.σreg
  have hbσ := base_lt hσF H.σreg
  have hlt : ∀ {ξ η}, WNF ξ → WNF η → Lt ξ η → Lt η σ → Lt ξ σ := fun hξ hη hξη hησ =>
    lt_transY hξ hη hσF hξη hησ
  have hns : ∀ ξ, isLimIdx ξ = false → limX ξ (y ξ) = y ξ := fun ξ hl => by
    obtain ⟨A, hA⟩ := F.xi ξ; rw [hA, limX_xi_not_lim hl]
  have hlim : ∀ ξ, isLimIdx ξ = true → limX ξ (y ξ) = base (y ξ) := fun ξ hl => by
    obtain ⟨A, hA⟩ := F.xi ξ; rw [hA, limX_xi_lim hl]
  have hBF : ∀ ξ, WNF ξ → Lt ξ σ → WNF (base (y ξ)) := fun ξ hξ hξσ => by
    obtain ⟨A, hA⟩ := F.xi ξ; have h := F.F ξ hξ hξσ; rw [hA] at h ⊢; exact wnf_base_xi h
  have hBy : ∀ ξ, WNF ξ → Lt ξ σ → Lt (base (y ξ)) (y ξ) := fun ξ hξ hξσ => by
    obtain ⟨A, hA⟩ := F.xi ξ; rw [hA]; exact psi_xi_lt_xi m A _
  have hfF : ∀ ξ, WNF ξ → Lt ξ σ → WNF (limX ξ (y ξ)) := fun ξ hξ hξσ => by
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact F.F ξ hξ hξσ
    · rw [hlim ξ hl]; exact hBF ξ hξ hξσ
  have hfle : ∀ ξ, WNF ξ → Lt ξ σ → Le (limX ξ (y ξ)) (y ξ) := fun ξ hξ hξσ => by
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact Or.inl rfl
    · rw [hlim ξ hl]; exact Or.inr (hBy ξ hξ hξσ)
  have hne0 : ∀ {ξ}, isLimIdx ξ = true → ξ ≠ .zero := fun hl e => by
    rw [e, isLimIdx_zero] at hl; cases hl
  have hy0B : ∀ ξ, WNF ξ → Lt ξ σ → isLimIdx ξ = true → Lt (y .zero) (base (y ξ)) :=
    fun ξ hξ hξσ hl => F.K .zero ξ WNF.zero hξ (zero_lt (hne0 hl)) hξσ
  have hbB : ∀ ξ, WNF ξ → Lt ξ σ → isLimIdx ξ = true → Lt (base σ) (base (y ξ)) :=
    fun ξ hξ hξσ hl => lt_of_le_of_ltY hbF (F.F .zero WNF.zero hσ0) (hBF ξ hξ hξσ)
      (H.bge .zero WNF.zero hσ0) (hy0B ξ hξ hξσ hl)
  -- 添字は始点未満
  have hgtB : ∀ ξ, WNF ξ → Lt ξ σ → Lt ξ (base (y ξ)) := by
    intro ξ hξ hξσ
    obtain ⟨A, hA⟩ := F.xi ξ
    have hyF := F.F ξ hξ hξσ
    have hge := F.ge ξ hξ hξσ
    rw [hA] at hyF hge ⊢
    have hB : WNF (.Psi (.Xi m A) (sc A)) := wnf_base_xi hyF
    have hAF := hyF.xi.2.1
    have hAC0 := ((baseOf_xi_iff m A _).mp (base_selfY hB)).2
    have hAC : inC A (sc A) (.Psi (.Xi m A) (sc A)) = true :=
      inC_mono _ _ _ _ _ hAC0 (fun _ _ h => h)
        (fun v hv h => lt_transY (hAF.of_mem_subs hv) hAF (succT_WNF hAF) h (lt_succT _))
    have hyC : inC (y ξ) (sc A) (.Psi (.Xi m A) (sc A)) = true := by
      rw [hA]; exact inC_xi_iff.mpr (Or.inr ⟨hAC, lt_succT A⟩)
    exact coll_psiY hB hξ (H.lo _ _ ξ (Cut.of_wnf hB) hξ hξσ hyC) hge
  -- 次の項が `C(g, d)` に入れば始点も入る
  have hBC : ∀ ξ η g d, WNF ξ → WNF η → Lt ξ η → Lt η σ → WNF g → g ≠ .zero → Cut d →
      inC (y ξ) g d = true → inC (y η) g d = true → inC (base (y ξ)) g d = true := by
    intro ξ η g d hξ hη hξη hησ hg hg0 hd hξC hηC
    have hξσ := hlt hξ hη hξη hησ
    obtain ⟨A, hA⟩ := F.xi ξ
    obtain ⟨A', hA'⟩ := F.xi η
    have hAA := F.amono ξ η A A' hξ hη hξη hησ hA hA'
    have hyy := F.mono ξ η hξ hη hξη hησ
    have hyF := F.F ξ hξ hξσ
    have hy'F := F.F η hη hησ
    rw [hA] at hyF hξC ⊢; rw [hA'] at hy'F hηC; rw [hA, hA'] at hyy
    have hB : WNF (.Psi (.Xi m A) (sc A)) := wnf_base_xi hyF
    show inC (.Psi (.Xi m A) (sc A)) g d = true
    by_cases hBd : Lt (.Psi (.Xi m A) (sc A)) d
    · exact inC_of_lt_cut hd g hB hBd
    have hXd : ¬ Lt (.Xi m A) d := fun h' => hBd (hd _ _ hB hyF (psi_xi_lt_xi m A _) h')
    have hX'd : ¬ Lt (.Xi m A') d := fun h' => hXd (hd _ _ hyF hy'F hyy h')
    obtain ⟨hAC, -⟩ := (inC_xi_iff.mp hξC).resolve_left hXd
    obtain ⟨-, hA'g⟩ := (inC_xi_iff.mp hηC).resolve_left hX'd
    have hAF := hyF.xi.2.1
    have hA'F := hy'F.xi.2.1
    exact inC_psi_iff.mpr (Or.inr ⟨hξC, inC_succT (inC_one hg0) hAC,
      lt_of_le_of_ltY (succT_WNF hAF) hA'F hg (succT_leY hAF hA'F hAA) hA'g⟩)
  have hsσ : ∀ ξ, WNF ξ → Lt ξ σ → Lt (succT ξ) σ := fun ξ hξ hξσ =>
    succT_lt_of_not_succ hξ hσF (not_isSucc_reg H.σreg) hξσ
  refine {
    props := ⟨hσF, hσ0, hfF, fun ξ hξ hξσ => ?_, fun ξ η hξ hη hξη hησ => ?_, fun x hx hxt => ?_⟩
    σreg := H.σreg
    σsub := H.σsub
    σle := H.σle
    pos := fun ξ hξ hξσ h0 => ?_
    σC := H.σC
    ub := fun g d ξ hg hg0 hd hξ hξσ hbC htC hξC => ?_
    lo := fun g d ξ hd hξ hξσ hC => ?_
    ge := fun ξ hξ hξσ => ?_
    gap := fun ξ v hξ hξσ hv hne hvt => ?_
    gapP := fun hp ξ v hξ hξσ hv hne hvt => ?_
    lclo := fun x ξ hx hxt hξ hξ0 hξσ hfr => ?_
    nsucc := fun ξ hξ hξσ hns' hne => ?_
    bge := fun ξ hξ hξσ => ?_
    lbK := fun m' e hlt' ξ hξ hξσ => ?_
    lbS := fun m' e hlt' ξ hξ hξσ => ?_
    ub2 := fun g d ξ η hg hg0 hd hξ hη hξη hησ hbC hξC hC => ?_
    bw := fun g d ξ L hd hξ hξσ hL hσL hC => ?_
    bC := fun g d ξ hg hg0 hd hξ hξσ hξb hC => ?_ }
  · -- lt
    exact lt_of_le_of_ltY (hfF ξ hξ hξσ) (F.F ξ hξ hξσ) ht (hfle ξ hξ hξσ) (hP.lt ξ hξ hξσ)
  · -- mono
    show Lt (limX ξ (y ξ)) (limX η (y η))
    have hξσ := hlt hξ hη hξη hησ
    cases hl : isLimIdx η
    · rw [hns η hl]
      exact lt_of_le_of_ltY (hfF ξ hξ hξσ) (F.F ξ hξ hξσ) (F.F η hη hησ) (hfle ξ hξ hξσ)
        (F.mono ξ η hξ hη hξη hησ)
    · rw [hlim η hl]
      exact lt_of_le_of_ltY (hfF ξ hξ hξσ) (F.F ξ hξ hξσ) (hBF η hη hησ) (hfle ξ hξ hξσ)
        (F.K ξ η hξ hη hξη hησ)
  · -- cof
    obtain ⟨ξ, hξ, hξσ, hle⟩ := hP.cof x hx hxt
    cases hl : isLimIdx ξ
    · exact ⟨ξ, hξ, hξσ, by show Le x (limX ξ (y ξ)); rw [hns ξ hl]; exact hle⟩
    · have hs := hsσ ξ hξ hξσ
      refine ⟨succT ξ, succT_WNF hξ, hs, ?_⟩
      show Le x (limX (succT ξ) (y (succT ξ)))
      rw [hns _ (isLimIdx_succT ξ)]
      exact Or.inr (lt_of_le_of_ltY hx (F.F ξ hξ hξσ) (F.F _ (succT_WNF hξ) hs) hle
        (F.mono ξ _ hξ (succT_WNF hξ) (lt_succT ξ) hs))
  · -- pos
    change limX ξ (y ξ) = .zero at h0
    cases hl : isLimIdx ξ
    · rw [hns ξ hl] at h0; exact H.pos ξ hξ hξσ h0
    · rw [hlim ξ hl] at h0
      obtain ⟨A, hA⟩ := F.xi ξ
      rw [hA] at h0; cases h0
  · -- ub
    show inC (limX ξ (y ξ)) g d = true
    have hyC := H.ub g d ξ hg hg0 hd hξ hξσ hbC htC hξC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact hyC
    · rw [hlim ξ hl]
      have hs := hsσ ξ hξ hξσ
      exact hBC ξ (succT ξ) g d hξ (succT_WNF hξ) (lt_succT ξ) hs hg hg0 hd hyC
        (H.ub g d (succT ξ) hg hg0 hd (succT_WNF hξ) hs hbC htC (inC_succT (inC_one hg0) hξC))
  · -- lo
    change inC (limX ξ (y ξ)) g d = true at hC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl] at hC; exact H.lo g d ξ hd hξ hξσ hC
    · rw [hlim ξ hl] at hC
      have hgt := hgtB ξ hξ hξσ
      have hB := hBF ξ hξ hξσ
      obtain ⟨A, hA⟩ := F.xi ξ
      rw [hA] at hC hgt hB
      change inC (.Psi (.Xi m A) (sc A)) g d = true at hC
      rcases inC_psi_iff.mp hC with h1 | ⟨hXC, -, -⟩
      · exact inC_of_lt_cut hd g hξ (hd _ _ hξ hB hgt h1)
      · exact H.lo g d ξ hd hξ hξσ (by rw [hA]; exact hXC)
  · -- ge
    show Le ξ (limX ξ (y ξ))
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact H.ge ξ hξ hξσ
    · rw [hlim ξ hl]; exact Or.inr (hgtB ξ hξ hξσ)
  · -- gap
    show Le v (limX ξ (y ξ))
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact H.gap ξ v hξ hξσ hv hne hvt
    · rw [hlim ξ hl]
      exact Or.inr (lt_of_le_of_ltY (ht.of_mem_subs hv) (F.F .zero WNF.zero hσ0) (hBF ξ hξ hξσ)
        (H.gap .zero v WNF.zero hσ0 hv hne hvt) (hy0B ξ hξ hξσ hl))
  · -- gapP
    show Lt v (limX ξ (y ξ))
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact H.gapP hp ξ v hξ hξσ hv hne hvt
    · rw [hlim ξ hl]
      exact lt_transY (ht.of_mem_subs hv) (F.F .zero WNF.zero hσ0) (hBF ξ hξ hξσ)
        (H.gapP hp .zero v WNF.zero hσ0 hv hne hvt) (hy0B ξ hξ hξσ hl)
  · -- lclo
    show Lt x (limX ξ (y ξ))
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact H.lclo x ξ hx hxt hξ hξ0 hξσ hfr
    · rw [hlim ξ hl]
      have hnl := (isLimIdx_iff ξ).mp hl
      have h1 : Lt one ξ := succT_lt_lim WNF.zero hξ hξ0 hnl
      obtain ⟨ζ, hζ, hζ0, hζξ, hlζ⟩ := exists_above_lim hξ h1 (fun e => hnl (Or.inr e)) (lfr σ x)
        (fun f hf => ⟨hx.of_mem_subs (lfr_spec hf).1, hfr f hf⟩)
      have hζσ := hlt hζ hξ hζξ hξσ
      exact lt_transY hx (F.F ζ hζ hζσ) (hBF ξ hξ hξσ) (H.lclo x ζ hx hxt hζ hζ0 hζσ hlζ)
        (F.K ζ ξ hζ hξ hζξ hξσ)
  · -- nsucc
    show ¬ isSucc (limX ξ (y ξ)) = true
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact H.nsucc ξ hξ hξσ hns' hne
    · rw [hlim ξ hl]
      obtain ⟨A, hA⟩ := F.xi ξ
      rw [hA]; simp [base, isSucc, summands, one]
  · -- bge
    show Le (base σ) (limX ξ (y ξ))
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact H.bge ξ hξ hξσ
    · rw [hlim ξ hl]; exact Or.inr (hbB ξ hξ hξσ hl)
  · -- lbK
    show Le (.M m') (limX ξ (y ξ))
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact H.lbK m' e hlt' ξ hξ hξσ
    · rw [hlim ξ hl]
      have hMF : WNF (.M m') := e ▸ hσF
      exact Or.inr (lt_of_le_of_ltY hMF (F.F .zero WNF.zero hσ0) (hBF ξ hξ hξσ)
        (H.lbK m' e hlt' .zero WNF.zero hσ0) (hy0B ξ hξ hξσ hl))
  · -- lbS
    show Le (succM m') (limX ξ (y ξ))
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact H.lbS m' e hlt' ξ hξ hξσ
    · rw [hlim ξ hl]
      have hMF : WNF (.M m') := e ▸ hσF
      exact Or.inr (lt_of_le_of_ltY (WNF.succM hMF.M) (F.F .zero WNF.zero hσ0) (hBF ξ hξ hξσ)
        (H.lbS m' e hlt' .zero WNF.zero hσ0) (hy0B ξ hξ hξσ hl))
  · -- ub2
    change inC (limX η (y η)) g d = true at hC
    show inC (limX ξ (y ξ)) g d = true
    have key : ∀ ζ, WNF ζ → Lt ζ η → (inC (base σ) g d = true ∨ Le (base σ) ζ) →
        inC ζ g d = true → inC (y ζ) g d = true := by
      intro ζ hζ hζη hb hζC
      have hζσ := hlt hζ hη hζη hησ
      cases hl : isLimIdx η
      · rw [hns η hl] at hC; exact H.ub2 g d ζ η hg hg0 hd hζ hη hζη hησ hb hζC hC
      · rw [hlim η hl] at hC
        have hK := F.K ζ η hζ hη hζη hησ
        have hB := hBF η hη hησ
        obtain ⟨A, hA⟩ := F.xi η
        rw [hA] at hC hK hB
        change inC (.Psi (.Xi m A) (sc A)) g d = true at hC
        rcases inC_psi_iff.mp hC with h1 | ⟨hXC, -, -⟩
        · exact inC_of_lt_cut hd g (F.F ζ hζ hζσ) (hd _ _ (F.F ζ hζ hζσ) hB hK h1)
        · exact H.ub2 g d ζ η hg hg0 hd hζ hη hζη hησ hb hζC (by rw [hA]; exact hXC)
    have hξσ := hlt hξ hη hξη hησ
    have hyξC := key ξ hξ hξη hbC hξC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact hyξC
    · rw [hlim ξ hl]
      have hsF := succT_WNF hξ
      have hsη : Le (succT ξ) η := succT_leY hξ hη hξη
      have hs := hsσ ξ hξ hξσ
      have hysC : inC (y (succT ξ)) g d = true := by
        rcases hsη with e' | hsη
        · have hl2 : isLimIdx η = false := by rw [← e']; exact isLimIdx_succT ξ
          rw [hns η hl2] at hC
          rw [e']; exact hC
        · exact key (succT ξ) hsF hsη
            (hbC.imp id (fun h => le_transY hbF hξ hsF h (Or.inr (lt_succT ξ))))
            (inC_succT (inC_one hg0) hξC)
      exact hBC ξ (succT ξ) g d hξ hsF (lt_succT ξ) hs hg hg0 hd hyξC hysC
  · -- bw
    change inC (limX ξ (y ξ)) g d = true at hC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl] at hC; exact H.bw g d ξ L hd hξ hξσ hL hσL hC
    · rw [hlim ξ hl] at hC
      have hbB' := hbB ξ hξ hξσ hl
      have hB := hBF ξ hξ hξσ
      obtain ⟨A, hA⟩ := F.xi ξ
      rw [hA] at hC hbB' hB
      change inC (.Psi (.Xi m A) (sc A)) g d = true at hC
      rcases inC_psi_iff.mp hC with h1 | ⟨hXC, -, -⟩
      · exact ⟨base σ, hbF, inC_of_lt_cut hd g hbF (hd _ _ hbF hB hbB' h1), Or.inl rfl,
          lt_transY hbF hσF hL hbσ hσL⟩
      · exact H.bw g d ξ L hd hξ hξσ hL hσL (by rw [hA]; exact hXC)
  · -- bC
    change inC (limX ξ (y ξ)) g d = true at hC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl] at hC; exact H.bC g d ξ hg hg0 hd hξ hξσ hξb hC
    · rw [hlim ξ hl] at hC
      have hbB' := hbB ξ hξ hξσ hl
      have hB := hBF ξ hξ hξσ
      obtain ⟨A, hA⟩ := F.xi ξ
      rw [hA] at hC hbB' hB
      change inC (.Psi (.Xi m A) (sc A)) g d = true at hC
      rcases inC_psi_iff.mp hC with h1 | ⟨hXC, -, -⟩
      · exact inC_of_lt_cut hd g hbF (hd _ _ hbF hB hbB' h1)
      · exact H.bC g d ξ hg hg0 hd hξ hξσ hξb (by rw [hA]; exact hXC)

/-! ### 極限添字で始点に置き換えた族の列（添字に使う形） -/

/-- 族の列 `y` を極限添字で始点に置き換えた列 `y'` の性質 -/
structure FamL (m : Nat) (q : Tm) (P : Option Tm) (σ : Tm) (y y' : Tm → Tm) : Prop where
  raw : FamBig m q P σ y
  F : ∀ ξ, WNF ξ → Lt ξ σ → WNF (y' ξ)
  ne0 : ∀ ξ, y' ξ ≠ .zero
  prin : ∀ ξ, isPrincipal (y' ξ) = true
  le : ∀ ξ, WNF ξ → Lt ξ σ → Le (y' ξ) (y ξ)
  eq0 : y' .zero = y .zero
  mono : ∀ ξ η, WNF ξ → WNF η → Lt ξ η → Lt η σ → Lt (y' ξ) (y' η)
  ub : ∀ g d ξ, WNF g → g ≠ .zero → Cut d → WNF ξ → Lt ξ σ → inC (base σ) g d = true →
    inC (.Xi m q) g d = true → ¬ Lt (.Xi m q) d → (∀ p, P = some p → inC p g d = true) →
    inC ξ g d = true → inC (y' ξ) g d = true
  lo : ∀ g d ξ, Cut d → WNF ξ → Lt ξ σ → inC (y' ξ) g d = true → inC ξ g d = true
  ub2 : ∀ g d ξ η, WNF g → g ≠ .zero → Cut d → WNF ξ → WNF η → Lt ξ η → Lt η σ →
    (inC (base σ) g d = true ∨ Le (base σ) ξ) → inC ξ g d = true → inC (y' η) g d = true →
    inC (y' ξ) g d = true
  bw : ∀ g d ξ L, Cut d → WNF ξ → Lt ξ σ → WNF L → Lt σ L → inC (y' ξ) g d = true →
    ∃ u, WNF u ∧ inC u g d = true ∧ Le (base σ) u ∧ Lt u L
  bC : ∀ g d ξ, WNF g → g ≠ .zero → Cut d → WNF ξ → Lt ξ σ → Le ξ (base σ) →
    inC (y' ξ) g d = true → inC (base σ) g d = true
  /-- 極限添字では、有限個の添字より上の前の添字の族の項が下にある -/
  dn : ∀ ξ, WNF ξ → Lt .zero ξ → Lt ξ σ → ∀ l : List Tm, (∀ f, f ∈ l → WNF f ∧ Lt f ξ) →
    ∃ ζ, WNF ζ ∧ Lt .zero ζ ∧ Lt ζ σ ∧ (∀ f, f ∈ l → Lt f ζ) ∧ Le (y ζ) (y' ξ)

namespace FamBig

variable {m : Nat} {q σ : Tm} {P : Option Tm} {y : Tm → Tm}

theorem base_wnf (F : FamBig m q P σ y) {ξ : Tm} (hξ : WNF ξ) (hξσ : Lt ξ σ) : WNF (base (y ξ)) := by
  obtain ⟨A, hA⟩ := F.xi ξ; have h := F.F ξ hξ hξσ; rw [hA] at h ⊢; exact wnf_base_xi h

theorem base_lt_self (F : FamBig m q P σ y) (ξ : Tm) : Lt (base (y ξ)) (y ξ) := by
  obtain ⟨A, hA⟩ := F.xi ξ; rw [hA]; exact psi_xi_lt_xi m A _

theorem lt_base (F : FamBig m q P σ y) {ξ : Tm} (hξ : WNF ξ) (hξσ : Lt ξ σ) : Lt ξ (base (y ξ)) := by
  obtain ⟨A, hA⟩ := F.xi ξ
  have hyF := F.F ξ hξ hξσ
  have hge := F.ge ξ hξ hξσ
  have hlo := F.lo
  rw [hA] at hyF hge ⊢
  have hB : WNF (.Psi (.Xi m A) (sc A)) := wnf_base_xi hyF
  have hAF := hyF.xi.2.1
  have hAC0 := ((baseOf_xi_iff m A _).mp (base_selfY hB)).2
  have hAC : inC A (sc A) (.Psi (.Xi m A) (sc A)) = true :=
    inC_mono _ _ _ _ _ hAC0 (fun _ _ h => h)
      (fun v hv h => lt_transY (hAF.of_mem_subs hv) hAF (succT_WNF hAF) h (lt_succT _))
  have hyC : inC (y ξ) (sc A) (.Psi (.Xi m A) (sc A)) = true := by
    rw [hA]; exact inC_xi_iff.mpr (Or.inr ⟨hAC, lt_succT A⟩)
  exact coll_psiY hB hξ (hlo _ _ ξ (Cut.of_wnf hB) hξ hξσ hyC) hge

theorem base_inC (F : FamBig m q P σ y) {ξ η g d : Tm} (hξ : WNF ξ) (hη : WNF η) (hξη : Lt ξ η)
    (hησ : Lt η σ) (hg : WNF g) (hg0 : g ≠ .zero) (hd : Cut d)
    (hξC : inC (y ξ) g d = true) (hηC : inC (y η) g d = true) : inC (base (y ξ)) g d = true := by
  have hξσ := lt_transY hξ hη F.σF hξη hησ
  obtain ⟨A, hA⟩ := F.xi ξ
  obtain ⟨A', hA'⟩ := F.xi η
  have hAA := F.amono ξ η A A' hξ hη hξη hησ hA hA'
  have hyy := F.mono ξ η hξ hη hξη hησ
  have hyF := F.F ξ hξ hξσ
  have hy'F := F.F η hη hησ
  rw [hA] at hyF hξC ⊢; rw [hA'] at hy'F hηC; rw [hA, hA'] at hyy
  have hB : WNF (.Psi (.Xi m A) (sc A)) := wnf_base_xi hyF
  show inC (.Psi (.Xi m A) (sc A)) g d = true
  by_cases hBd : Lt (.Psi (.Xi m A) (sc A)) d
  · exact inC_of_lt_cut hd g hB hBd
  have hXd : ¬ Lt (.Xi m A) d := fun h' => hBd (hd _ _ hB hyF (psi_xi_lt_xi m A _) h')
  have hX'd : ¬ Lt (.Xi m A') d := fun h' => hXd (hd _ _ hyF hy'F hyy h')
  obtain ⟨hAC, -⟩ := (inC_xi_iff.mp hξC).resolve_left hXd
  obtain ⟨-, hA'g⟩ := (inC_xi_iff.mp hηC).resolve_left hX'd
  have hAF := hyF.xi.2.1
  have hA'F := hy'F.xi.2.1
  exact inC_psi_iff.mpr (Or.inr ⟨hξC, inC_succT (inC_one hg0) hAC,
    lt_of_le_of_ltY (succT_WNF hAF) hA'F hg (succT_leY hAF hA'F hAA) hA'g⟩)

/-- 族の列を極限添字で始点に置き換えた列 -/
theorem toL (F : FamBig m q P σ y) : FamL m q P σ y (fun ξ => limX ξ (y ξ)) := by
  have hσF := F.σF
  have hσ0 := F.pos
  have hbF := wnf_base hσF F.σreg
  have hlt : ∀ {ξ η}, WNF ξ → WNF η → Lt ξ η → Lt η σ → Lt ξ σ := fun hξ hη hξη hησ =>
    lt_transY hξ hη hσF hξη hησ
  have hns : ∀ ξ, isLimIdx ξ = false → limX ξ (y ξ) = y ξ := fun ξ hl => by
    obtain ⟨A, hA⟩ := F.xi ξ; rw [hA, limX_xi_not_lim hl]
  have hlim : ∀ ξ, isLimIdx ξ = true → limX ξ (y ξ) = base (y ξ) := fun ξ hl => by
    obtain ⟨A, hA⟩ := F.xi ξ; rw [hA, limX_xi_lim hl]
  have hBF := fun ξ (hξ : WNF ξ) (hξσ : Lt ξ σ) => F.base_wnf hξ hξσ
  have hfF : ∀ ξ, WNF ξ → Lt ξ σ → WNF (limX ξ (y ξ)) := fun ξ hξ hξσ => by
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact F.F ξ hξ hξσ
    · rw [hlim ξ hl]; exact hBF ξ hξ hξσ
  have hne0 : ∀ {ξ}, isLimIdx ξ = true → ξ ≠ .zero := fun hl e => by
    rw [e, isLimIdx_zero] at hl; cases hl
  have hbB : ∀ ξ, WNF ξ → Lt ξ σ → isLimIdx ξ = true → Lt (base σ) (base (y ξ)) :=
    fun ξ hξ hξσ hl => lt_transY hbF (F.F .zero WNF.zero hσ0) (hBF ξ hξ hξσ)
      (F.blt .zero WNF.zero hσ0) (F.K .zero ξ WNF.zero hξ (zero_lt (hne0 hl)) hξσ)
  have hsσ : ∀ ξ, WNF ξ → Lt ξ σ → Lt (succT ξ) σ := fun ξ hξ hξσ =>
    succT_lt_of_not_succ hξ hσF (not_isSucc_reg F.σreg) hξσ
  refine {
    raw := F
    F := hfF
    ne0 := fun ξ => ?_
    prin := fun ξ => ?_
    le := fun ξ hξ hξσ => ?_
    eq0 := by show limX .zero (y .zero) = y .zero; exact limX_zero _
    mono := fun ξ η hξ hη hξη hησ => ?_
    ub := fun g d ξ hg hg0 hd hξ hξσ hbC hqC hqd hpC hξC => ?_
    lo := fun g d ξ hd hξ hξσ hC => ?_
    ub2 := fun g d ξ η hg hg0 hd hξ hη hξη hησ hbC hξC hC => ?_
    bw := fun g d ξ L hd hξ hξσ hL hσL hC => ?_
    bC := fun g d ξ hg hg0 hd hξ hξσ hξb hC => ?_
    dn := fun ξ hξ hξ0 hξσ l hl' => ?_ }
  · show limX ξ (y ξ) ≠ .zero
    obtain ⟨A, hA⟩ := F.xi ξ
    cases hl : isLimIdx ξ
    · rw [hA, limX_xi_not_lim hl]; intro e; cases e
    · rw [hA, limX_xi_lim hl]; intro e; cases e
  · show isPrincipal (limX ξ (y ξ)) = true
    obtain ⟨A, hA⟩ := F.xi ξ
    cases hl : isLimIdx ξ
    · rw [hA, limX_xi_not_lim hl]; rfl
    · rw [hA, limX_xi_lim hl]; rfl
  · show Le (limX ξ (y ξ)) (y ξ)
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact Or.inl rfl
    · rw [hlim ξ hl]; exact Or.inr (F.base_lt_self ξ)
  · show Lt (limX ξ (y ξ)) (limX η (y η))
    have hξσ := hlt hξ hη hξη hησ
    have hle : Le (limX ξ (y ξ)) (y ξ) := by
      cases hl : isLimIdx ξ
      · rw [hns ξ hl]; exact Or.inl rfl
      · rw [hlim ξ hl]; exact Or.inr (F.base_lt_self ξ)
    cases hl : isLimIdx η
    · rw [hns η hl]
      exact lt_of_le_of_ltY (hfF ξ hξ hξσ) (F.F ξ hξ hξσ) (F.F η hη hησ) hle
        (F.mono ξ η hξ hη hξη hησ)
    · rw [hlim η hl]
      exact lt_of_le_of_ltY (hfF ξ hξ hξσ) (F.F ξ hξ hξσ) (hBF η hη hησ) hle
        (F.K ξ η hξ hη hξη hησ)
  · show inC (limX ξ (y ξ)) g d = true
    have hyC := F.ub g d ξ hg hg0 hd hξ hξσ hbC hqC hqd hpC hξC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact hyC
    · rw [hlim ξ hl]
      have hs := hsσ ξ hξ hξσ
      exact F.base_inC hξ (succT_WNF hξ) (lt_succT ξ) hs hg hg0 hd hyC
        (F.ub g d (succT ξ) hg hg0 hd (succT_WNF hξ) hs hbC hqC hqd hpC (inC_succT (inC_one hg0) hξC))
  · change inC (limX ξ (y ξ)) g d = true at hC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl] at hC; exact F.lo g d ξ hd hξ hξσ hC
    · rw [hlim ξ hl] at hC
      have hgt := F.lt_base hξ hξσ
      have hB := hBF ξ hξ hξσ
      obtain ⟨A, hA⟩ := F.xi ξ
      rw [hA] at hC hgt hB
      change inC (.Psi (.Xi m A) (sc A)) g d = true at hC
      rcases inC_psi_iff.mp hC with h1 | ⟨hXC, -, -⟩
      · exact inC_of_lt_cut hd g hξ (hd _ _ hξ hB hgt h1)
      · exact F.lo g d ξ hd hξ hξσ (by rw [hA]; exact hXC)
  · change inC (limX η (y η)) g d = true at hC
    show inC (limX ξ (y ξ)) g d = true
    have key : ∀ ζ, WNF ζ → Lt ζ η → (inC (base σ) g d = true ∨ Le (base σ) ζ) →
        inC ζ g d = true → inC (y ζ) g d = true := by
      intro ζ hζ hζη hb hζC
      have hζσ := hlt hζ hη hζη hησ
      cases hl : isLimIdx η
      · rw [hns η hl] at hC; exact F.ub2 g d ζ η hg hg0 hd hζ hη hζη hησ hb hζC hC
      · rw [hlim η hl] at hC
        have hK := F.K ζ η hζ hη hζη hησ
        have hB := hBF η hη hησ
        obtain ⟨A, hA⟩ := F.xi η
        rw [hA] at hC hK hB
        change inC (.Psi (.Xi m A) (sc A)) g d = true at hC
        rcases inC_psi_iff.mp hC with h1 | ⟨hXC, -, -⟩
        · exact inC_of_lt_cut hd g (F.F ζ hζ hζσ) (hd _ _ (F.F ζ hζ hζσ) hB hK h1)
        · exact F.ub2 g d ζ η hg hg0 hd hζ hη hζη hησ hb hζC (by rw [hA]; exact hXC)
    have hξσ := hlt hξ hη hξη hησ
    have hyξC := key ξ hξ hξη hbC hξC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]; exact hyξC
    · rw [hlim ξ hl]
      have hsF := succT_WNF hξ
      have hsη : Le (succT ξ) η := succT_leY hξ hη hξη
      have hs := hsσ ξ hξ hξσ
      have hysC : inC (y (succT ξ)) g d = true := by
        rcases hsη with e' | hsη
        · have hl2 : isLimIdx η = false := by rw [← e']; exact isLimIdx_succT ξ
          rw [hns η hl2] at hC
          rw [e']; exact hC
        · exact key (succT ξ) hsF hsη
            (hbC.imp id (fun h => le_transY hbF hξ hsF h (Or.inr (lt_succT ξ))))
            (inC_succT (inC_one hg0) hξC)
      exact F.base_inC hξ hsF (lt_succT ξ) hs hg hg0 hd hyξC hysC
  · change inC (limX ξ (y ξ)) g d = true at hC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl] at hC; exact F.bw g d ξ L hd hξ hξσ hL hσL hC
    · rw [hlim ξ hl] at hC
      have hbB' := hbB ξ hξ hξσ hl
      have hB := hBF ξ hξ hξσ
      obtain ⟨A, hA⟩ := F.xi ξ
      rw [hA] at hC hbB' hB
      change inC (.Psi (.Xi m A) (sc A)) g d = true at hC
      rcases inC_psi_iff.mp hC with h1 | ⟨hXC, -, -⟩
      · exact ⟨base σ, hbF, inC_of_lt_cut hd g hbF (hd _ _ hbF hB hbB' h1), Or.inl rfl,
          lt_transY hbF hσF hL (base_lt hσF F.σreg) hσL⟩
      · exact F.bw g d ξ L hd hξ hξσ hL hσL (by rw [hA]; exact hXC)
  · change inC (limX ξ (y ξ)) g d = true at hC
    cases hl : isLimIdx ξ
    · rw [hns ξ hl] at hC; exact F.bC g d ξ hg hg0 hd hξ hξσ hξb hC
    · rw [hlim ξ hl] at hC
      have hbB' := hbB ξ hξ hξσ hl
      have hB := hBF ξ hξ hξσ
      obtain ⟨A, hA⟩ := F.xi ξ
      rw [hA] at hC hbB' hB
      change inC (.Psi (.Xi m A) (sc A)) g d = true at hC
      rcases inC_psi_iff.mp hC with h1 | ⟨hXC, -, -⟩
      · exact inC_of_lt_cut hd g hbF (hd _ _ hbF hB hbB' h1)
      · exact F.bC g d ξ hg hg0 hd hξ hξσ hξb (by rw [hA]; exact hXC)
  · show ∃ ζ, WNF ζ ∧ Lt .zero ζ ∧ Lt ζ σ ∧ (∀ f, f ∈ l → Lt f ζ) ∧ Le (y ζ) (limX ξ (y ξ))
    cases hl : isLimIdx ξ
    · rw [hns ξ hl]
      exact ⟨ξ, hξ, hξ0, hξσ, fun f hf => (hl' f hf).2, Or.inl rfl⟩
    · rw [hlim ξ hl]
      have hnl := (isLimIdx_iff ξ).mp hl
      have h1 : Lt one ξ := succT_lt_lim WNF.zero hξ hξ0 hnl
      obtain ⟨ζ, hζ, hζ0, hζξ, hlζ⟩ := exists_above_lim hξ h1 (fun e => hnl (Or.inr e)) l hl'
      exact ⟨ζ, hζ, hζ0, hlt hζ hξ hζξ hξσ, hlζ, Or.inr (F.K ζ ξ hζ hξ hζξ hξσ)⟩

end FamBig

namespace FamL

variable {m : Nat} {q σ : Tm} {P : Option Tm} {y y' : Tm → Tm}

theorem σF (L : FamL m q P σ y y') : WNF σ := L.raw.σF
theorem σreg (L : FamL m q P σ y y') : IsRegY σ := L.raw.σreg
theorem σρ (L : FamL m q P σ y y') : Lt σ (.Xi m q) := L.raw.σρ
theorem σsub (L : FamL m q P σ y y') : σ ∈ subs q := L.raw.σsub
theorem σC (L : FamL m q P σ y y') : ∀ g d, Cut d → inC q g d = true → inC σ g d = true := L.raw.σC
theorem pos (L : FamL m q P σ y y') : Lt .zero σ := L.raw.pos

theorem ltρ (L : FamL m q P σ y y') (hρ : WNF (.Xi m q)) {ξ : Tm} (hξ : WNF ξ) (hξσ : Lt ξ σ) :
    Lt (y' ξ) (.Xi m q) :=
  lt_of_le_of_ltY (L.F ξ hξ hξσ) (L.raw.F ξ hξ hξσ) hρ (L.le ξ hξ hξσ)
    (L.raw.ltρ ξ hξ hξσ)

theorem seed (L : FamL m q P σ y y') : ∀ p, P = some p → Lt p (y' .zero) := fun p hp => by
  rw [L.eq0]; exact L.raw.seed p hp

theorem le0 (L : FamL m q P σ y y') {ξ : Tm} (hξ : WNF ξ) (hξσ : Lt ξ σ) : Le (y' .zero) (y' ξ) := by
  by_cases h0 : ξ = .zero
  · rw [h0]; exact Or.inl rfl
  · exact Or.inr (L.mono .zero ξ WNF.zero hξ (zero_lt h0) hξσ)

end FamL


end MahloOCF.FS
