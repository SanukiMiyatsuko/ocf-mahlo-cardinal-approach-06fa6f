import Mahlo.FS.ContAll

/-! 崩壊 `Ψ_π(X)` の列の連続性（`ContPsi`）。

* `X = 0`、`Ω` への崩壊の後者：共終数は正則項でない。
* `Ξ_m(q)` への崩壊の後者：列は族の閉包（種 `Ψ_{Ξ_m(q)}(X')` か底）なので `cont_mahloVK` から。
* 極限 `X = pre + R`：列は `Ψ_π(pre ⊕ (c ⊕ R[·]))`（`R` の共終数 `σ < π`）か、
  `Ψ_π(pre ⊕ (c ⊕ R[y_·]))`（`y` は `σ` の族の閉包、外に足す型の対角化）。前者は `R` の連続性から、後者は `R` と
  族の閉包の連続性の合成から。他の場合の共終数は正則項でない。 -/

namespace MahloOCF.FS

open Tm

/-- `Ψ_π(pre ⊕ (c ⊕ g(·)))` は、`g` が単調で極限の添字 `ξ` で連続なら `ξ` で連続 -/
theorem cont_psi_apx {π c ξ : Tm} {pre : List Tm} {g : Tm → Tm} (hπ : WNF π) (hT : IsTgt π)
    (hPF : WNF (ofSummands pre)) (hcF : WNF c) (hξ : WNF ξ) (hlim : isLimIdx ξ = true)
    (hg : ∀ η, WNF η → Le η ξ → WNF (g η))
    (hmono : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Le η ξ → Lt (g ζ) (g η)) (hc : ContAt g ξ) :
    ContAt (fun η => .Psi π (apx pre c (g η))) ξ := by
  have hl := (isLimIdx_iff ξ).mp hlim
  have h0 : Lt .zero ξ := zero_lt (fun e => hl (Or.inl e))
  have hA1 : ∀ η, WNF η → Le η ξ → WNF (oadd c (g η)) := fun η hη hle => wnf_oadd hcF (hg η hη hle)
  have hm1 : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Le η ξ → Lt (oadd c (g ζ)) (oadd c (g η)) :=
    fun ζ η hζ hη hζη hle => oadd_lt_oadd hcF
      (hg ζ hζ (Or.inr (lt_of_lt_of_leY hζ hη hξ hζη hle))) (hg η hη hle) (hmono ζ η hζ hη hζη hle)
  have c1 := contAt_oadd hcF hξ hlim hg hmono hc
  have c2 := contAt_oadd hPF hξ hlim hA1 hm1 c1
  exact contAt_psi (A := fun η => apx pre c (g η)) hπ hT hξ h0
    (wnf_oadd hPF (hA1 ξ hξ (Or.inl rfl)))
    (fun η hη hηξ => wnf_oadd hPF (hA1 η hη (Or.inr hηξ)))
    (fun ζ η hζ hη hζη hηξ => oadd_lt_oadd hPF (hA1 ζ hζ (Or.inr (lt_transY hζ hη hξ hζη hηξ)))
      (hA1 η hη (Or.inr hηξ)) (hm1 ζ η hζ hη hζη (Or.inr hηξ))) c2

/-- 種 `Ψ_{Ξ_m(q)}(β)`（`q < β`）の上の族の閉包の連続性 -/
theorem cont_mahloVK_psi {m : Nat} {q β σ : Tm} (hp : WNF (.Psi (.Xi m q) β)) (hqβ : Lt q β)
    (hRc : ∀ R, R ∈ summands q → ContInv R)
    (hdom : (mahloVK m q (info q).sums (.Xi m q) (some (.Psi (.Xi m q) β))).dom = .big σ)
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξσ : Lt ξ σ) :
    ContAt (mahloVK m q (info q).sums (.Xi m q) (some (.Psi (.Xi m q) β))).big ξ := by
  have hρ := hp.psi.piF
  have hqF := hρ.xi.2.1
  have SP := seedPack_psi hp hqβ
  have SH := seedHull_psi hp hqβ
  have hRinv : ∀ R, R ∈ summands q → Inv R := fun R hR => inv_of R (summands_WNF q hqF R hR).1
  have F := famBig_mahloVK hρ hRinv
    (fun p' hp' => by cases hp'; exact ⟨hp, lt_psi_targetY hp, rfl⟩)
    (fun p' hp' _ _ => by cases hp'; exact seedHyp_valid hp)
    (fun p' hp' he => by
      cases hp'
      obtain ⟨A, hA⟩ := app_xi_first (τ := .Xi m q) (m := m) (pre := preT (info q).sums)
        (R := lastT (info q).sums) (r := lastS (info q).sums) (P := .zero) (c := .zero)
      rw [hA] at he; cases he)
    hdom
  refine cont_mahloVK hρ (fun p' hp' => ?_) (fun f hf => ⟨_, rfl, SP.frq f hf⟩)
    (fun _ p' hp' _ => by
      cases hp'; exact ⟨_, SP, Or.inl rfl, fun pre R rest G => SH.splitFr G (inv_of R G.hRF)⟩)
    (fun _ _ p' hp' he => ?_)
    (fun _ _ p' hp' _ _ => by
      cases hp'; exact ⟨_, SP, Or.inl rfl, fun pre R rest G _ _ => SH.splitFr G (inv_of R G.hRF)⟩)
    (fun R hR => hRc R hR) hdom F hξ hlim hξσ
  · cases hp'; exact ⟨hp, lt_psi_targetY hp, rfl⟩
  · exfalso
    cases hp'
    obtain ⟨A, hA⟩ := app_xi_first (τ := .Xi m q) (m := m) (pre := preT (info q).sums)
      (R := lastT (info q).sums) (r := lastS (info q).sums) (P := .zero) (c := .zero)
    rw [hA] at he; cases he

/-- 底（種は `Ξ_m(q)` の前線の最大）の族の閉包の連続性 -/
theorem cont_mahloVK_floor {m : Nat} {q σ : Tm} (hρ : WNF (.Xi m q))
    (hRc : ∀ R, R ∈ summands q → ContInv R)
    (hdom : (mahloVK m q (info q).sums (.Xi m q) (maxL (frB (.Xi m q) (.Xi m q)))).dom = .big σ)
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξσ : Lt ξ σ) :
    ContAt (mahloVK m q (info q).sums (.Xi m q) (maxL (frB (.Xi m q) (.Xi m q)))).big ξ := by
  obtain ⟨hm, hqF, -, -⟩ := hρ.xi
  have hRinv : ∀ R, R ∈ summands q → Inv R := fun R hR => inv_of R (summands_WNF q hqF R hR).1
  have hpm : ∀ p, maxL (frB (.Xi m q) (.Xi m q)) = some p → p ∈ fr (.Xi m q) (.Xi m q) :=
    fun p hp => by rw [← frB_eq_fr]; exact maxL_mem hp
  refine cont_mahloVK hρ (front_max_spec hρ) (fun f hf => ?_) (fun hsq p hp hnl => ?_)
    (fun hq0 hsq p hp he => (floor_first_ne hρ hq0 hsq hRinv (hpm p hp) he).elim)
    (fun hq0 hsq p hp h1 h2 => floor_pgt hρ hq0 hsq p hp h1 h2) (fun R hR => hRc R hR) hdom
    (famBig_floor hρ hRinv hdom) hξ hlim hξσ
  · have hf' : f ∈ frB (.Xi m q) (.Xi m q) := by rw [frB_eq_fr]; exact (fr_rho_iff hρ).mpr hf
    cases hP0 : maxL (frB (.Xi m q) (.Xi m q)) with
    | none => rw [maxL_none hP0] at hf'; cases hf'
    | some p =>
      exact ⟨p, rfl, maxL_le (fun x hx => by rw [frB_eq_fr] at hx; exact (fr_elem hρ hx).1) hP0 f hf'⟩
  · exfalso
    apply hnl
    have hyF := xi_pred_wnf hρ hsq
    obtain ⟨ys, hys⟩ := summands_of_isSucc hsq
    have hpq := (fr_rho_iff hρ).mp (hpm p hp)
    obtain ⟨u, hu, hpu⟩ := mem_fr_iff.mp hpq
    rw [hys] at hu
    rcases List.mem_append.mp hu with hu | hu
    · exact ltB_iff.mpr (fr_lt_xi hyF (mem_fr_iff.mpr ⟨u, by rw [summands_predT hqF hys]; exact hu, hpu⟩))
    · rw [List.mem_singleton.mp hu] at hpu
      rw [fr_M_one hm p hpu]; exact ltB_iff.mpr (one_lt_xi hyF)

/-- `Ξ_m(q)` への崩壊で引数が後者の場合 -/
theorem contInv_psi_succ_xi {m : Nat} {q X : Tm} (ht : WNF (.Psi (.Xi m q) X)) (hs : isSucc X = true)
    (hRc : ∀ R, R ∈ summands q → ContInv R) : ContInv (.Psi (.Xi m q) X) := by
  intro σ hd ξ hξ hlim hξσ
  have hP := ht.psi
  have hρ := hP.piF
  have hXF := hP.aF
  rw [dom_psi] at hd
  show ContAt (cs (.Xi m q) X).big ξ
  by_cases hqX : Lt q (predT X)
  · have hpF : WNF (.Psi (.Xi m q) (predT X)) := psi_pred_wnf ht hs (fun n d e => by cases e; exact hqX)
    have hv : validR (.Xi m q) (pred X) = true := ltB_iff.mpr hqX
    have hcs := cs_succ_xi hXF hs hv
    have hpred : pred X = predT X := rfl
    rw [hpred] at hcs
    rw [hcs] at hd ⊢
    exact cont_mahloVK_psi hpF hqX hRc hd hξ hlim hξσ
  · have hv : validR (.Xi m q) (pred X) = false := by
      cases e : validR (.Xi m q) (pred X) with
      | false => rfl
      | true => exact absurd (ltB_iff.mp e) hqX
    have hcs := cs_succ_xi_floor hXF hs hv
    rw [hcs] at hd ⊢
    exact cont_mahloVK_floor hρ hRc hd hξ hlim hξσ

/-- 極限 `X` の素の近似（`R` の共終数 `σ < π`）の連続性 -/
theorem contAt_psi_lim_big {π X R σ c ξ : Tm} {pre : List Tm} (ht : WNF (.Psi π X))
    (hsX : summands X = pre ++ [R]) (hcs : cs π X = .app π (.psi π) pre R (info R).seq .zero c)
    (hcF : WNF c) (hRd : dom R = .big σ) (hRc : ContInv R) (hξ : WNF ξ) (hlim : isLimIdx ξ = true)
    (hξσ : Lt ξ σ) : ContAt (fundBig (.Psi π X)) ξ := by
  have hP := ht.psi
  have hXn : NFL (pre ++ [R]) := by rw [← hsX]; exact nfl_summands hP.aF
  have hPF := wnf_ofSummands (nfl_append_left hXn)
  have hR := hXn.1 R (by simp)
  have hRP := ((inv_of R hR.1).2 σ hRd).props
  have hf : ∀ η, WNF η → Le η ξ → fundBig (.Psi π X) η = .Psi π (apx pre c (fundBig R η)) := by
    intro η hη hle
    rw [fundBig_psi, hcs]
    exact congrArg (Tm.Psi π) (combine_psi_zero pre hcF (hRP.nf_le hξ hξσ η hη hle))
  exact contAt_congr hξ (fun η hη hle => (hf η hη hle).symm)
    (cont_psi_apx hP.piF hP.tgt hPF hcF hξ hlim (hRP.nf_le hξ hξσ) (hRP.mono_le hξ hξσ)
      (hRc σ hRd ξ hξ hlim hξσ))

/-- `Ψ_{Ξ_k(A)}(b)` は極限の添字 -/
theorem isLimIdx_psi_xi (k : Nat) (A b : Tm) : isLimIdx (.Psi (.Xi k A) b) = true := by
  have hp : isPrincipal (Tm.Psi (.Xi k A) b) = true := rfl
  simp [isLimIdx, isSucc_principal hp, one]

/-- 族の閉包を添字にする外に足す型の対角化の連続性 -/
theorem contAt_a2 {π X R : Tm} {pre : List Tm} {k : Nat} {e p c τ : Tm} (H : A2 π X R pre k e p c)
    (hec : ∀ a, a ∈ summands e → ContInv a) (hRc : ContInv R)
    (hdom : (mahloVK k e (info e).sums (.Xi k e) (some p)).dom = .big τ)
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξτ : Lt ξ τ) :
    ContAt (fundBig (.Psi π X)) ξ := by
  obtain ⟨β, hpβ, hβF⟩ := H.hpform
  subst hpβ
  have hP := H.ht.psi
  have hXn : NFL (pre ++ [R]) := by rw [← H.hsX]; exact nfl_summands hP.aF
  have hPF := wnf_ofSummands (nfl_append_left hXn)
  have hRP := H.hRi.props
  have hσF := H.hσ
  have FL := famL_a2 H hdom
  have hτF := FL.raw.σF
  have hle_τ : ∀ η, WNF η → Le η ξ → Lt η τ := fun η hη hle => lt_of_le_of_ltY hη hξ hτF hle hξτ
  have hyσ : ∀ η, WNF η → Lt η τ →
      Lt ((mahloVK k e (info e).sums (.Xi k e) (some (.Psi (.Xi k e) β))).big η) (.Xi k e) :=
    fun η hη hητ => lt_of_le_of_ltY (FL.F η hη hητ) (FL.raw.F η hη hητ) hσF (FL.le η hη hητ)
      (FL.raw.ltρ η hη hητ)
  have hcS := cont_mahloVK_psi hβF (hβF.psi.act k e rfl) hec hdom hξ hlim hξτ
  have hyL : isLimIdx ((mahloVK k e (info e).sums (.Xi k e) (some (.Psi (.Xi k e) β))).big ξ) = true := by
    rw [mahloVK_big hdom ξ]
    obtain ⟨A, hA⟩ := FL.raw.xi ξ
    have hA' : (mahloVK k e (info e).sums (.Xi k e) (some (.Psi (.Xi k e) β))).bigRaw ξ = .Xi k A := hA
    rw [hA', limX_xi_lim hlim]
    exact isLimIdx_psi_xi k A _
  have hRξ := hRc (.Xi k e) H.hRd _ (FL.F ξ hξ hξτ) hyL (hyσ ξ hξ hξτ)
  have hg : ContAt (fun η => fundBig R
      ((mahloVK k e (info e).sums (.Xi k e) (some (.Psi (.Xi k e) β))).big η)) ξ := by
    intro x hx hlt
    obtain ⟨ζ, hζ, hζy, hxζ⟩ := hRξ x hx hlt
    obtain ⟨η, hη, hηξ, hζη⟩ := hcS ζ hζ hζy
    have hητ := lt_transY hη hξ hτF hηξ hξτ
    have hζσ := lt_transY hζ (FL.F ξ hξ hξτ) hσF hζy (hyσ ξ hξ hξτ)
    exact ⟨η, hη, hηξ, lt_transY hx (hRP.nf ζ hζ hζσ) (hRP.nf _ (FL.F η hη hητ) (hyσ η hη hητ)) hxζ
      (hRP.mono ζ _ hζ (FL.F η hη hητ) hζη (hyσ η hη hητ))⟩
  have hf : ∀ η, WNF η → Le η ξ → fundBig (.Psi π X) η = .Psi π (apx pre c (fundBig R
      ((mahloVK k e (info e).sums (.Xi k e) (some (.Psi (.Xi k e) β))).big η))) := by
    intro η hη hle
    have hητ := hle_τ η hη hle
    rw [fundBig_psi, H.hcs]
    exact congrArg (Tm.Psi π)
      (combine_psi_zero pre H.hadj.cF (hRP.nf _ (FL.F η hη hητ) (hyσ η hη hητ)))
  exact contAt_congr hξ (fun η hη hle => (hf η hη hle).symm)
    (cont_psi_apx hP.piF hP.tgt hPF H.hadj.cF hξ hlim
      (fun η hη hle => hRP.nf _ (FL.F η hη (hle_τ η hη hle)) (hyσ η hη (hle_τ η hη hle)))
      (fun ζ η hζ hη hζη hle =>
        have hητ := hle_τ η hη hle
        have hζτ := lt_transY hζ hη hτF hζη hητ
        hRP.mono _ _ (FL.F ζ hζ hζτ) (FL.F η hη hητ) (FL.mono ζ η hζ hη hζη hητ) (hyσ η hη hητ))
      hg)

/-- 塔の始点の置き換え（`outFix`）は働かないか、族の閉包を添字にする -/
theorem outFix_app_cases (τ : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD) (P c : Tm) :
    outFix (.app τ g pre R r P c) = .app τ g pre R r P c ∨
    ∃ k e, r.dom = .big (.Xi k e) ∧ ltB (.Xi k e) τ = false ∧
      ltB (.Psi (.Xi k e) (oadd (ofSummands pre) R)) (.Psi τ (oadd (ofSummands pre) R)) = true ∧
      outFix (.app τ g pre R r P c) =
        .iapp g pre r P c (famSeq r.famOf (.Xi k e) (some (a2Seed (.Xi k e) τ))) := by
  cases hd : r.dom with
  | big σ =>
    cases σ with
    | Xi k e =>
      cases h1 : ltB (Xi k e) τ
      · cases h2 : outsideMode τ (Xi k e) g pre R
        · exact Or.inl (by simp [outFix, hd, h1, h2])
        · cases h3 : ltB (Psi (Xi k e) (oadd (ofSummands pre) R)) (Psi τ (oadd (ofSummands pre) R))
          · exact Or.inl (by simp [outFix, hd, h1, h2, h3])
          · refine Or.inr ⟨k, e, rfl, h1, h3, ?_⟩
            simp only [outFix, hd, h1, h2, h3, Bool.not_false, Bool.and_self, ↓reduceIte]
      · exact Or.inl (by simp [outFix, hd, h1])
    | _ => exact Or.inl (by simp [outFix, hd])
  | _ => exact Or.inl (by simp [outFix, hd])

/-- 崩壊の場合の連続性 -/
theorem contPsi_proof : ContPsi := by
  intro π X ht ih
  have hP := ht.psi
  have hX := hP.aF
  by_cases hX0 : X = .zero
  · subst hX0
    rcases ht.psi_shape with rfl | ⟨c, rfl, -⟩ | ⟨n, p, rfl⟩
    · intro σ hd; rw [dom_psi, cs_zero_om] at hd; split at hd <;> simp [SeqD.dom] at hd
    · intro σ hd; rw [dom_psi, cs_zero_om] at hd; split at hd <;> simp [SeqD.dom] at hd
    · exact absurd (ht.psi.act n p rfl) (not_lt_zero p)
  by_cases hs : isSucc X = true
  · rcases ht.psi_shape with rfl | ⟨c, rfl, -⟩ | ⟨n, p, rfl⟩
    · intro σ hd; rw [dom_psi, cs_succ_om hX hs] at hd; simp [SeqD.dom] at hd
    · intro σ hd; rw [dom_psi, cs_succ_om hX hs] at hd; simp [SeqD.dom] at hd
    · have hqF := hP.piF.xi.2.1
      exact contInv_psi_succ_xi ht hs (fun R hR => ih R (by
        have := size_le_of_mem_subs (mem_subs_of_mem_summands hR)
        simp only [Tm.size]; omega) (summands_WNF p hqF R hR).1)
  -- 極限
  have hne := summands_ne_nil hX0
  obtain ⟨pre, R, hsX⟩ : ∃ pre R, summands X = pre ++ [R] :=
    ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
  have hRX : R ∈ summands X := by rw [hsX]; simp
  have hR := summands_WNF X hX R hRX
  have hRsz : R.size < (Tm.Psi π X).size := by
    have := size_le_of_mem_subs (mem_subs_of_mem_summands hRX)
    simp only [Tm.size]; omega
  have hRc := ih R hRsz hR.1
  obtain ⟨c, hmk, hadj⟩ := mkApp_plain ht hsX hs ((info R).seq.first)
  have hcs0 : cs π X = outFix (.app π (.psi π) pre R (info R).seq .zero c) := by
    rw [cs_lim_eq hX hsX hs, hmk]; rfl
  rcases outFix_app_cases π (.psi π) pre R (info R).seq .zero c with hO | ⟨k, e, hrd, h1, h3, hO⟩
  · rw [hO] at hcs0
    intro σ hd ξ hξ hlim hξσ
    have hd' := hd
    rw [dom_psi, hcs0] at hd'
    cases hr : (info R).seq.dom with
    | big σR =>
      simp only [SeqD.dom, hr] at hd'
      cases hl : ltB σR π with
      | true =>
        rw [hl] at hd'
        simp only [↓reduceIte, Cof.big.injEq] at hd'
        subst hd'
        exact contAt_psi_lim_big ht hsX hcs0 hadj.cF hr hRc hξ hlim hξσ
      | false =>
        rw [hl] at hd'
        simp at hd'
    | _ => simp [SeqD.dom, hr] at hd'
  · -- 外に足す型の対角化（族の閉包を添字にする）
    have hRd : dom R = .big (.Xi k e) := hrd
    have hRi := (inv_of R hR.1).2 _ hRd
    have hσF := hRi.props.σF
    have hπF := hP.piF
    have hXe := eq_oadd_of_summands hX hsX
    have h3' : Lt (.Psi (.Xi k e) X) (.Psi π X) := by rw [hXe]; exact ltB_iff.mp h3
    have hπσ : Lt π (.Xi k e) := by
      rcases triY hπF hσF with h | h | h
      · exact h
      · rw [h] at h3'; exact absurd h3' (Lt.irrefl _)
      · rw [ltB_iff.mpr h] at h1; cases h1
    have hT : ¬ Lt (.Psi π X) (.Psi (.Xi k e) X) := by
      intro hT
      have l1 := lev_le_of_lt_gen hT
      have l2 := lev_le_of_lt_gen h3'
      have hl : lev π = lev (Tm.Xi k e) := by simp only [lev] at l1 l2 ⊢; omega
      rcases (lt_psi_psiY hl).mp hT with ⟨e1, -⟩ | ⟨-, h, -⟩ | ⟨-, -, hb⟩
      · exact Lt.ne hπσ e1
      · exact Lt.asymmY hπF hσF hπσ h
      · rcases (lt_psi_psiY hl.symm).mp h3' with ⟨e1, -⟩ | ⟨-, -, hb'⟩ | ⟨-, h, -⟩
        · exact Lt.ne hπσ e1.symm
        · rw [hb] at hb'; cases hb'
        · exact h hπσ
    have hσM : ∀ m, Tm.Xi k e ≠ .M m := fun m h => by cases h
    obtain ⟨k', e', p, c', hσeq, H⟩ := a2_mk ht hsX hs hRd hRi hπσ hσM hT (fun u _ hu => inv_of u hu)
    cases hσeq
    have hec : ∀ a, a ∈ summands e → ContInv a := by
      intro a ha
      refine ih a ?_ (summands_WNF e hσF.xi.2.1 a ha).1
      have h1 := size_le_of_mem_subs (mem_subs_of_mem_summands ha)
      have h2 := size_le_of_mem_subs hRi.σsub
      have h3 := size_le_of_mem_subs (mem_subs_of_mem_summands hRX)
      simp only [Tm.size] at h1 h2 h3 ⊢
      omega
    intro τ hd ξ hξ hlim hξτ
    rw [dom_psi, H.hcs] at hd
    cases hs' : (mahloVK k e (info e).sums (.Xi k e) (some p)).dom with
    | big τ' =>
      simp only [SeqD.dom, hs', Cof.big.injEq] at hd
      subst hd
      exact contAt_a2 H hec hRc hs' hξ hlim hξτ
    | _ => simp [SeqD.dom, hs'] at hd

/-- 全ての標準形の列は、共終数（正則項）未満の極限の添字で連続 -/
theorem contInv_of : ∀ t : Tm, WNF t → ContInv t := contInv_all contPsi_proof

end MahloOCF.FS

/-! `#print axioms` の出力を固定する検査。 -/

/-- info: 'MahloOCF.FS.contInv_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.FS.contInv_of
