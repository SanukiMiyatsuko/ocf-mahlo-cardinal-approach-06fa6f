import Mahlo.FS.BachLift

/-! 崩壊の 0 番目の形。

極限の引数 `X = pre + R` の崩壊 `Ψ_π(X)` の 0 番目は `Ψ_π(pre ⊕ (c ⊕ x))`（`c` は調整、`x` は `R` の列の
添字 `γ ≥ 0` の項なので `x ≥ R[0]`）（`psi_lim_f0`）。対角化（素・`M_m`・外に足す型・族の閉包）を含む全ての
場合で成り立つ。 -/

namespace MahloOCF.FS

open Tm

/-! ### 補題 -/

theorem bigProps_mono_le {t σ : Tm} (h : BigProps t σ) {ξ η : Tm} (hξ : WNF ξ) (hη : WNF η)
    (hξη : Le ξ η) (hησ : Lt η σ) : Le (fundBig t ξ) (fundBig t η) := by
  rcases hξη with rfl | hlt
  · exact Or.inl rfl
  · exact Or.inr (h.mono ξ η hξ hη hlt hησ)

/-- 調整の形：`0`（下限が `pre` で始まらない）か `rt + 1`（下限 `δ = pre ⊕ rt`） -/
def AdjShape (π : Tm) (pre : List Tm) (c : Tm) : Prop :=
  (c = .zero ∧ tailRaw (argR? π) pre = none) ∨ ∃ rt, tailRaw (argR? π) pre = some rt ∧ c = sc rt

/-- 調整 `adjOf` は `0` か `rt + 1` -/
theorem adjOf_shape (π : Tm) (pre : List Tm) : AdjShape π pre (adjOf π pre) := by
  unfold adjOf
  cases h : tailRaw (argR? π) pre with
  | none => exact Or.inl ⟨by simp [h], h⟩
  | some rt => exact Or.inr ⟨rt, h, by simp [h]⟩

theorem adj_shape {π c : Tm} {pre : List Tm} (h : c = adjOf π pre) : AdjShape π pre c :=
  h ▸ adjOf_shape π pre

/-- 対角化（ψ への崩壊）の 0 番目は添字 `0` か `kTop` での近似 -/
theorem diag_zero (π σ : Tm) (pre : List Tm) (R : Tm) (r : Sq) (c : Tm) :
    ∃ γ, diag π σ none pre R r c 0 = ap π none pre c (r.big γ) ∧
      (γ = .zero ∨ ∃ m, σ = .M m ∧ γ = kTop π m pre R r) := by
  unfold diag
  dsimp only
  split
  · split
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inr ⟨_, rfl, rfl⟩⟩
  · contradiction
  · split
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inl rfl⟩

/-- 対角化（ψ への崩壊）の項は近似の値 -/
theorem diag_nat_psi (π σ : Tm) (pre : List Tm) (R : Tm) (r : Sq) (c : Tm) (n : Nat) :
    ∃ γ, diag π σ none pre R r c n = ap π none pre c (r.big γ) := by
  unfold diag
  dsimp only
  split
  · split <;> exact ⟨_, rfl⟩
  · contradiction
  · split <;> exact ⟨_, rfl⟩

/-- `Ψ_σ(X) < Ψ_π(X)`（`π < σ`）なら `Ψ_π(X) < Ψ_σ(X)` でない -/
theorem not_lt_psi_of_ltB {π σ X : Tm} (hπ : WNF π) (hσ : WNF σ) (hπσ : Lt π σ)
    (h : ltB (.Psi σ X) (.Psi π X) = true) : ¬ Lt (.Psi π X) (.Psi σ X) := by
  have h' : Lt (.Psi σ X) (.Psi π X) := ltB_iff.mp h
  have hl1 : lev σ ≤ lev π := by have := lev_le_of_lt_gen h'; simpa [lev] using this
  have hl2 : lev π ≤ lev σ := lev_le_of_lt_gen hπσ
  have hl : lev π = lev σ := Nat.le_antisymm hl2 hl1
  have hb : baseOf π (.Psi σ X) = false := by
    rcases (lt_psi_psiY hl.symm).mp h' with ⟨e, -⟩ | ⟨-, -, hb⟩ | ⟨-, hn, -⟩
    · exact absurd e.symm (Lt.ne hπσ)
    · exact hb
    · exact absurd hπσ hn
  intro hlt
  rcases (lt_psi_psiY hl).mp hlt with ⟨e, -⟩ | ⟨-, hσπ, -⟩ | ⟨-, -, hb'⟩
  · exact Lt.ne hπσ e
  · exact Lt.asymmY hπ hσ hπσ hσπ
  · rw [hb] at hb'; cases hb'

/-! ### 極限の引数の崩壊の 0 番目 -/

/-- 外に足す型かどうかは決まる -/
theorem out_or_not (σ π Y : Tm) :
    (∃ k e, σ = .Xi k e ∧ σ ≠ π ∧ ltB (.Psi σ Y) (.Psi π Y) = true) ∨
      ¬ ∃ k e, σ = .Xi k e ∧ σ ≠ π ∧ ltB (.Psi σ Y) (.Psi π Y) = true := by
  cases σ with
  | Xi k e =>
    if h1 : Tm.Xi k e = π then exact Or.inr fun ⟨_, _, _, h, _⟩ => h h1
    else
      by_cases h2 : ltB (.Psi (.Xi k e) Y) (.Psi π Y) = true
      · exact Or.inl ⟨k, e, rfl, h1, h2⟩
      · exact Or.inr fun ⟨_, _, e', _, h⟩ => by cases e'; exact h2 h
  | _ => exact Or.inr fun ⟨_, _, h, _⟩ => by cases h

/-- 極限の引数の崩壊の 0 番目は `Ψ_π(pre ⊕ (c ⊕ x))`（`x ≥ R[0]`） -/
theorem psi_lim_f0 {π X R : Tm} {pre : List Tm} (ht : WNF (.Psi π X)) (hsX : summands X = pre ++ [R])
    (hns : ¬ isSucc X = true) :
    ∃ c x, fund (.Psi π X) .zero = .Psi π (apx pre c x) ∧ WNF c ∧ WNF x ∧ Le (fund R .zero) x ∧
      AdjShape π pre c := by
  have hP := ht.psi
  have hX := hP.aF
  have hπ := hP.piF
  have hXn : NFL (pre ++ [R]) := by rw [← hsX]; exact nfl_summands hX
  have hR := hXn.1 R (by simp)
  have hR0 : R ≠ .zero := by intro e; rw [e] at hR; cases hR.2
  have hRns : ¬ isSucc R = true := by rw [← isSucc_of_last hsX hR.2]; exact hns
  have hRi := inv_of R hR.1
  obtain ⟨c, hc, hadj⟩ := adjOf_ok ht hsX hns (fund R .zero)
  have hcF := hadj.cF
  have hcS : AdjShape π pre c := hc ▸ adjOf_shape π pre
  -- 0 番目が近似 `Ψ_π(pre ⊕ (c ⊕ x))` なら結論
  have fin : ∀ x, WNF x → Le (fund R .zero) x → fund (.Psi π X) .zero = ap π none pre c x →
      ∃ c x, fund (.Psi π X) .zero = .Psi π (apx pre c x) ∧ WNF c ∧ WNF x ∧ Le (fund R .zero) x ∧
        AdjShape π pre c := fun x hx hle h => ⟨c, x, by rw [h, ap_none pre hcF hx], hcF, hx, hle, hcS⟩
  cases hd : dom R with
  | zero => exact absurd ((dom_eq_zero_iff hR.1).mp hd) hR0
  | one => exact absurd ((dom_eq_one_iff hR.1).mp hd) hRns
  | omega =>
    have hr : (info R).1.dom = .omega := hd
    have hcs := cs_lim_app ht hsX hns hc (fun _ _ h => by rw [hr] at h; cases h)
    have hdt : dom (.Psi π X) = .omega := by rw [dom_psi, hcs]; simp only [app, hr]
    refine fin _ ((hRi.1 hd).props.nf 0) (by rw [fund_zero_omega hd]; exact Or.inl rfl) ?_
    rw [fund_zero_omega hdt, fundNat_psi, hcs]
    simp only [app, hr]; rfl
  | big σ =>
    have hr : (info R).1.dom = .big σ := hd
    have hB := hRi.2 σ hd
    have hBP := hB.props
    have hR0F : WNF (fundBig R .zero) := hBP.nf _ WNF.zero hBP.pos
    have hfR : fund R .zero = fundBig R .zero := fund_zero_big hd
    by_cases hσπ' : ltB σ π = true
    · have hlt : ltB σ π = true := hσπ'
      have hcs := cs_lim_app ht hsX hns hc (fun _ _ h => by rw [hr] at h; cases h; exact Or.inl hlt)
      have hdt : dom (.Psi π X) = .big σ := by
        rw [dom_psi, hcs]; simp only [app, hr, hlt, ↓reduceIte]
      refine fin _ hR0F (by rw [hfR]; exact Or.inl rfl) ?_
      rw [fund_zero_big hdt, fundBig_psi, hcs]
      simp only [app, limX_psi]; rfl
    have hσπ : ¬ Lt σ π := fun h => hσπ' (ltB_iff.mpr h)
    have hlt : ltB σ π = false := by simpa using hσπ'
    have hσF := hBP.σF
    have hXe : X = oadd (ofSummands pre) R := eq_oadd_of_summands hX hsX
    rcases out_or_not σ π (oadd (ofSummands pre) R) with hout | hout
    · -- 族の閉包を添字にする場合（`A2`）
      obtain ⟨k, e', rfl, hne, hTt⟩ := hout
      have hπσ : Lt π (.Xi k e') := by
        rcases triY hπ hσF with h1 | h1 | h1
        · exact h1
        · exact absurd h1.symm hne
        · exact absurd h1 hσπ
      have hT : ¬ Lt (.Psi π X) (.Psi (.Xi k e') X) := by
        rw [hXe]; exact not_lt_psi_of_ltB hπ hσF hπσ hTt
      obtain ⟨k', e'', p, c', heq, H⟩ := a2_mk ht hsX hns hd hB hπσ
        (fun m h0 => by cases h0) hT (fun u _ hu => inv_of u hu)
      cases heq
      have hcc : c' = c := H.hmk.trans hc.symm
      subst hcc
      have hcs := H.hcs
      cases hs : (mahloVK k e' (info e').2 (.Xi k e') (some p)).dom with
      | zero => exact absurd hs (mahloVK_dom_ne _ _ _ _ _).1
      | one => exact absurd hs (mahloVK_dom_ne _ _ _ _ _).2
      | omega =>
        have F := famNat_a2 H hs
        have hdt : dom (.Psi π X) = .omega := by rw [dom_psi, hcs]; simp only [app, hs]
        refine fin _ (hBP.nf _ (F.F 0) (F.ltρ 0))
          (by rw [hfR]; exact bigProps_mono_le hBP WNF.zero (F.F 0) (zero_le _) (F.ltρ 0)) ?_
        rw [fund_zero_omega hdt, fundNat_psi, hcs]; rfl
      | big τ =>
        have F := famL_a2 H hs
        have hdt : dom (.Psi π X) = .big τ := by rw [dom_psi, hcs]; simp only [app, hs]
        have hy0F := F.F .zero WNF.zero F.pos
        have hy0σ := F.ltρ H.hσ WNF.zero F.pos
        refine fin _ (hBP.nf _ hy0F hy0σ)
          (by rw [hfR]; exact bigProps_mono_le hBP WNF.zero hy0F (zero_le _) hy0σ) ?_
        rw [fund_zero_big hdt, fundBig_psi, hcs]
        simp only [app, limX_psi]; rfl
    · -- 対角化
      have hcs := cs_lim_app ht hsX hns hc (fun m e h => by
        rw [hr] at h; cases h
        by_cases he : Tm.Xi m e = π
        · exact Or.inr (Or.inl he)
        · refine Or.inr (Or.inr ?_)
          cases h3 : ltB (.Psi (.Xi m e) (oadd (ofSummands pre) R)) (.Psi π (oadd (ofSummands pre) R))
          · rfl
          · exact absurd ⟨m, e, rfl, he, h3⟩ hout)
      have hdt : dom (.Psi π X) = .omega := by
        rw [dom_psi, hcs]; simp only [app, hr, hlt, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨γ, hγ, hγc⟩ := diag_zero π σ pre R (info R).1 c
      have hγF : WNF γ ∧ (γ = .zero ∨ Lt γ σ) := by
        rcases hγc with rfl | ⟨m, rfl, rfl⟩
        · exact ⟨WNF.zero, Or.inl rfl⟩
        · have hπM : Lt π (.M m) := by
            rcases triY hπ hσF with h' | e' | h'
            · exact h'
            · exact absurd e' (hP.tgt.notM m)
            · exact absurd h' hσπ
          obtain ⟨h1, h2, -⟩ := kTop_spec (pre := pre) (R := R) (r := (info R).1) hσF.M hπ hπM
          exact ⟨h1, Or.inr h2⟩
      have hxF : WNF (fundBig R γ) := by
        rcases hγF.2 with h0 | h0
        · rw [h0]; exact hR0F
        · exact hBP.nf γ hγF.1 h0
      refine fin _ hxF ?_ ?_
      · rw [hfR]
        rcases hγF.2 with h0 | h0
        · rw [h0]; exact Or.inl rfl
        · exact bigProps_mono_le hBP WNF.zero hγF.1 (zero_le γ) h0
      · rw [fund_zero_omega hdt, fundNat_psi, hcs]
        simp only [app, hr, hlt, Bool.false_eq_true, ↓reduceIte]
        exact hγ

end MahloOCF.FS
