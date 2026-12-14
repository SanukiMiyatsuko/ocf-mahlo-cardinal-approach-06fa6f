import Mahlo.FS.Cont

/-! 基本列の連続性（続き）：有限個の添字の上界、崩壊 `Ψ_π(A(·))` の連続性、`Ξ_m` の族の連続性。 -/

namespace MahloOCF.FS

open Tm

/-! ### 共通の添字 -/

/-- 上に閉じた条件が有限個の元それぞれに `ξ` 未満のある添字で成り立つなら、共通の添字で成り立つ -/
theorem common_idx {ξ : Tm} (hξ : WNF ξ) (h0 : Lt .zero ξ) {Q : Tm → Tm → Prop}
    (hup : ∀ a ζ η, WNF ζ → WNF η → Lt ζ η → Lt η ξ → Q a ζ → Q a η) :
    ∀ l : List Tm, (∀ a, a ∈ l → ∃ η, WNF η ∧ Lt η ξ ∧ Q a η) →
      ∃ η, WNF η ∧ Lt η ξ ∧ ∀ a, a ∈ l → Q a η
  | [], _ => ⟨.zero, WNF.zero, h0, fun a ha => by cases ha⟩
  | a :: l, h => by
    obtain ⟨η1, h1, h1ξ, hq1⟩ := h a List.mem_cons_self
    obtain ⟨η2, h2, h2ξ, hq2⟩ := common_idx hξ h0 hup l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rcases triY h1 h2 with hl | e | hl
    · refine ⟨η2, h2, h2ξ, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hup _ _ _ h1 h2 hl h2ξ hq1
      · exact hq2 b hb
    · subst e
      refine ⟨η1, h1, h1ξ, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hq1
      · exact hq2 b hb
    · refine ⟨η1, h1, h1ξ, fun b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hq1
      · exact hup _ _ _ h2 h1 hl h1ξ (hq2 b hb)

/-- 単調な列について、`ξ` 未満の添字での値未満という条件は上に閉じている -/
theorem lt_up {ξ : Tm} (hξ : WNF ξ) {f : Tm → Tm} (hf : ∀ η, WNF η → Lt η ξ → WNF (f η))
    (hmono : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Lt η ξ → Lt (f ζ) (f η)) {x ζ η : Tm}
    (hx : WNF x) (hζ : WNF ζ) (hη : WNF η) (hζη : Lt ζ η) (hηξ : Lt η ξ) (h : Lt x (f ζ)) :
    Lt x (f η) :=
  lt_transY hx (hf ζ hζ (lt_transY hζ hη hξ hζη hηξ)) (hf η hη hηξ) h
    (hmono ζ η hζ hη hζη hηξ)

/-! ### 崩壊 -/

/-- 引数 `A(·)` が `ξ` で連続かつ単調なら、`Ψ_π(A(·))` も `ξ` で連続 -/
theorem contAt_psi {π ξ : Tm} {A : Tm → Tm} (hπ : WNF π) (hT : IsTgt π) (hξ : WNF ξ)
    (h0 : Lt .zero ξ) (hAξ : WNF (A ξ)) (hA : ∀ η, WNF η → Lt η ξ → WNF (A η))
    (hmono : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Lt η ξ → Lt (A ζ) (A η))
    (hc : ContAt A ξ) : ContAt (fun η => .Psi π (A η)) ξ := by
  intro x hx hlt
  let Q : Tm → Tm → Prop := fun a η => ∀ Y, a = .Psi π Y → WNF Y → Lt Y (A ξ) → Lt Y (A η)
  have hup : ∀ a ζ η, WNF ζ → WNF η → Lt ζ η → Lt η ξ → Q a ζ → Q a η :=
    fun a ζ η hζ hη hζη hηξ hq Y hY hYF hYA =>
      lt_up hξ hA hmono hYF hζ hη hζη hηξ (hq Y hY hYF hYA)
  obtain ⟨η, hη, hηξ, hall⟩ := common_idx hξ h0 hup (subs x) (fun a ha => by
    cases a with
    | Psi p Y =>
      cases hb : ltB Y (A ξ) with
      | false =>
        refine ⟨.zero, WNF.zero, h0, fun Y' e _ hY' => ?_⟩
        cases e
        rw [ltB_iff.mpr hY'] at hb; cases hb
      | true =>
        have hYF : WNF Y := (hx.of_mem_subs ha).psi.aF
        obtain ⟨η, hη, hηξ, hYη⟩ := hc Y hYF (ltB_iff.mp hb)
        exact ⟨η, hη, hηξ, fun Y' e _ _ => by cases e; exact hYη⟩
    | _ => exact ⟨.zero, WNF.zero, h0, fun Y' e => by cases e⟩)
  exact ⟨η, hη, hηξ, below_transfer hπ hT x hx (fun Y hYs hYlt =>
    hall _ hYs Y rfl (hx.of_mem_subs hYs).psi.aF hYlt) hlt⟩

/-- 2 つの上に閉じた条件の共通の添字 -/
theorem common2 {ξ : Tm} {Q1 Q2 : Tm → Prop}
    (hup1 : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Lt η ξ → Q1 ζ → Q1 η)
    (hup2 : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Lt η ξ → Q2 ζ → Q2 η)
    (h1 : ∃ η, WNF η ∧ Lt η ξ ∧ Q1 η) (h2 : ∃ η, WNF η ∧ Lt η ξ ∧ Q2 η) :
    ∃ η, WNF η ∧ Lt η ξ ∧ Q1 η ∧ Q2 η := by
  obtain ⟨η1, h1F, h1ξ, hq1⟩ := h1
  obtain ⟨η2, h2F, h2ξ, hq2⟩ := h2
  rcases triY h1F h2F with hl | e | hl
  · exact ⟨η2, h2F, h2ξ, hup1 _ _ h1F h2F hl h2ξ hq1, hq2⟩
  · subst e; exact ⟨η1, h1F, h1ξ, hq1, hq2⟩
  · exact ⟨η1, h1F, h1ξ, hq1, hup2 _ _ h2F h1F hl h1ξ hq2⟩

/-! ### `Ξ_m` の族 -/

theorem floorLev_eq_M {m k : Nat} (hk : 1 ≤ k) (hm : k + 1 = m) : floorLev m = .M k := by
  unfold floorLev kTerm
  rw [if_neg (by omega)]
  congr 1
  omega

/-- `Ξ_m(A(·))` の族の、極限添字 `ξ` での連続性（引数 `A` は抽象化）。
`B < A_ξ` での `Ξ_m(B)` は、`A` の連続性で手前に来るか、`y_0` 未満であればよい -/
theorem famXi_contG {m : Nat} {q σ : Tm} {P : Option Tm} {y A : Tm → Tm}
    (hm : 1 ≤ m) (hρF : WNF (.Xi m q)) (F : FamBig m q P σ y)
    (hy : ∀ η, WNF η → Lt η σ → y η = .Xi m (A η))
    (hAF : ∀ η, WNF η → Lt η σ → WNF (A η))
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξσ : Lt ξ σ)
    (hAC : inC (A ξ) (A ξ) (y .zero) = true)
    (hXi : ∀ B, WNF (.Xi m B) → Lt B (A ξ) → inC B B (base (y ξ)) = true →
      (∃ η, WNF η ∧ Lt η ξ ∧ Lt B (A η)) ∨ Lt (.Xi m B) (y .zero)) :
    ∀ x, WNF x → Lt x (base (y ξ)) → ∃ η, WNF η ∧ Lt η ξ ∧ Lt x (y η) := by
  have hσF := F.σF
  have hl := (isLimIdx_iff ξ).mp hlim
  have h0ξ : Lt .zero ξ := zero_lt (fun e => hl (Or.inl e))
  have h0σ : Lt .zero σ := F.pos
  have hy0F := F.F .zero WNF.zero h0σ
  have hMF : WNF (.M m) := WNF.M' hm
  -- `A_ξ ∉ C(g, x)`（`g ≥ A_ξ`）なら `x < y_0`
  have hhard : ∀ x g, WNF x → WNF g → Le (A ξ) g →
      inC (A ξ) g x = false → Lt x (y .zero) := by
    intro x g hx hg hAg hn
    rcases triY hx hy0F with h | e | h
    · exact h
    · exfalso
      subst e
      rw [inC_mono_g (hAF ξ hξ hξσ) (hAF ξ hξ hξσ) hg hAg hAC] at hn
      cases hn
    · exfalso
      have hC : inC (A ξ) g x = true :=
        inC_mono _ _ _ _ _ hAC
          (fun v hv hvlt => lt_transY ((hAF ξ hξ hξσ).of_mem_subs hv) hy0F hx hvlt h)
          (fun v hv hvlt => lt_of_lt_of_leY ((hAF ξ hξ hξσ).of_mem_subs hv) (hAF ξ hξ hξσ) hg hvlt hAg)
      rw [hC] at hn
      cases hn
  have hAmono : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Lt η σ → Lt (A ζ) (A η) :=
    fun ζ η hζ hη hζη hησ => F.amono ζ η _ _ hζ hη hζη hησ
      (hy ζ hζ (lt_transY hζ hη hσF hζη hησ)) (hy η hη hησ)
  have hyξ := hy ξ hξ hξσ
  have hAξ := hAF ξ hξ hξσ
  have hπF : WNF (.Xi m (A ξ)) := by rw [← hyξ]; exact F.F ξ hξ hξσ
  have hV : base (y ξ) = .Psi (.Xi m (A ξ))
      (succT (A ξ)) := by rw [hyξ]; rfl
  have hVF : WNF (base (y ξ)) := by rw [hyξ]; exact wnf_base_xi hπF
  have hVM : Lt (base (y ξ)) (.M m) :=
    lt_transY hVF (F.F ξ hξ hξσ) hMF (F.base_lt_self ξ)
      (lt_transY (F.F ξ hξ hξσ) hρF hMF (F.ltρ ξ hξ hξσ) (xi_lt_M q))
  have hOF : IsOF (base (y ξ)) := by rw [hV]; exact Or.inr ⟨_, _, _, rfl⟩
  have hV1 : 1 ≤ lev (base (y ξ)) := by rw [hV]; simp only [lev]; exact hm
  have hyOF : ∀ η, WNF η → Lt η σ → IsOF (y η) := fun η hη hησ => by
    rw [hy η hη hησ]; exact Or.inl ⟨_, _, rfl⟩
  have hy1 : ∀ η, WNF η → Lt η σ → 1 ≤ lev (y η) := fun η hη hησ => by
    rw [hy η hη hησ]; simp only [lev]; exact hm
  have hyF' : ∀ η, WNF η → Lt η ξ → WNF (y η) := fun η hη hηξ =>
    F.F η hη (lt_transY hη hξ hσF hηξ hξσ)
  have hymono : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Lt η ξ → Lt (y ζ) (y η) :=
    fun ζ η hζ hη hζη hηξ => F.mono ζ η hζ hη hζη (lt_transY hη hξ hσF hηξ hξσ)
  have done0 : ∀ x, Lt x (y .zero) → ∃ η, WNF η ∧ Lt η ξ ∧ Lt x (y η) :=
    fun x h => ⟨.zero, WNF.zero, h0ξ, h⟩
  intro x
  induction x using size_induction with
  | h x ih =>
  intro hx hlt
  have hxM : Lt x (.M m) := lt_transY hx hVF hMF hlt hVM
  have hlt' := hlt
  rw [hV] at hlt'
  have hlev : lev x ≤ m := by have := lev_le_of_lt_gen hlt'; simpa [lev] using this
  rcases Nat.lt_or_eq_of_le hlev with hlx | hlx
  · exact done0 x (lt_y0_of_lev_big F hm hx hlx)
  cases x with
  | zero => exact absurd (show 1 ≤ lev Tm.zero from hlx ▸ hm) (by decide)
  | M k =>
    simp only [lev] at hlx
    have e := floorLev_eq_M hx.M hlx
    exact done0 _ (e ▸ F.bot)
  | plus a b =>
    obtain ⟨ha, -, -, -⟩ := hx.plus
    obtain ⟨η, hη, hηξ, haη⟩ := ih a (by simp only [Tm.size]; omega) ha
      ((lt_plus_prin_iffY hx hOF.principal).mp hlt)
    exact ⟨η, hη, hηξ, (lt_plus_prin_iffY hx (F.prin η)).mpr haη⟩
  | Om e =>
    have heF := hx.om.1
    obtain ⟨η, hη, hηξ, heη⟩ := ih e (by simp only [Tm.size]; omega) heF
      ((lt_om_OF' hOF hV1).mp hlt)
    have hησ := lt_transY hη hξ hσF hηξ hξσ
    exact ⟨η, hη, hηξ, (lt_om_OF' (hyOF η hη hησ) (hy1 η hη hησ)).mpr heη⟩
  | Xi n B =>
    simp only [lev] at hlx
    subst hlx
    obtain ⟨hgt, hbase⟩ := (lt_xi_psi_iff (π := .Xi n (A ξ))
      (n := n) rfl).mp hlt'
    have hBF := hx.xi.2.1
    have hxlt : Lt (.Xi n B) (.Xi n (A ξ)) := lt_of_gtY hπF hx hgt
    obtain ⟨-, hBC⟩ := (baseOf_xi_iff n B _).mp hbase
    rcases triY hBF hAξ with hBA | e | hAB
    · -- `B < A_ξ`
      rcases hXi B hx hBA (by rw [hV]; exact hBC) with h1 | hlow
      rotate_left
      · exact done0 _ hlow
      have h2 := common_idx hξ h0ξ
        (Q := fun a η => WNF a → IsNode a → Lt a (.Psi (.Xi n (A ξ))
          (succT (A ξ))) → Lt a (y η))
        (fun a ζ η hζ hη hζη hηξ hq haF hn ha => lt_transY haF
          (hyF' ζ hζ (lt_transY hζ hη hξ hζη hηξ)) (hyF' η hη hηξ) (hq haF hn ha)
          (hymono ζ η hζ hη hζη hηξ))
        (subs B) (fun a ha => by
          have hsz : a.size < (Tm.Xi n B).size := by
            have := size_le_of_mem_subs ha; simp only [Tm.size]; omega
          have haF := hBF.of_mem_subs ha
          cases a with
          | Xi k c =>
            cases hb : ltB (Tm.Xi k c) (.Psi (.Xi n (A ξ))
                (succT (A ξ))) with
            | false => exact ⟨.zero, WNF.zero, h0ξ, fun _ _ h => by rw [ltB_iff.mpr h] at hb; cases hb⟩
            | true =>
              obtain ⟨η, hη, hηξ, h⟩ := ih _ hsz haF (by rw [hV]; exact ltB_iff.mp hb)
              exact ⟨η, hη, hηξ, fun _ _ _ => h⟩
          | Psi p c =>
            cases hb : ltB (Tm.Psi p c) (.Psi (.Xi n (A ξ))
                (succT (A ξ))) with
            | false => exact ⟨.zero, WNF.zero, h0ξ, fun _ _ h => by rw [ltB_iff.mpr h] at hb; cases hb⟩
            | true =>
              obtain ⟨η, hη, hηξ, h⟩ := ih _ hsz haF (by rw [hV]; exact ltB_iff.mp hb)
              exact ⟨η, hη, hηξ, fun _ _ _ => h⟩
          | _ =>
            exact ⟨.zero, WNF.zero, h0ξ, fun _ hn => by
              rcases hn with ⟨_, _, e⟩ | ⟨_, _, e⟩ <;> cases e⟩)
      obtain ⟨η, hη, hηξ, hq1, hq2⟩ := common2
        (Q1 := fun η => Lt B (A η))
        (Q2 := fun η => ∀ a, a ∈ subs B → WNF a → IsNode a →
          Lt a (.Psi (.Xi n (A ξ))
          (succT (A ξ))) → Lt a (y η))
        (fun ζ η hζ hη hζη hηξ hq => by
          have hησ := lt_transY hη hξ hσF hηξ hξσ
          exact lt_transY hBF (hAF ζ hζ (lt_transY hζ hη hσF hζη hησ)) (hAF η hη hησ) hq
            (hAmono ζ η hζ hη hζη hησ))
        (fun ζ η hζ hη hζη hηξ hq a ha haF hn hlta => lt_transY haF
          (hyF' ζ hζ (lt_transY hζ hη hξ hζη hηξ)) (hyF' η hη hηξ) (hq a ha haF hn hlta)
          (hymono ζ η hζ hη hζη hηξ))
        h1 (by
          obtain ⟨η, hη, hηξ, h⟩ := h2
          exact ⟨η, hη, hηξ, fun a ha => h a ha⟩)
      have hησ := lt_transY hη hξ hσF hηξ hξσ
      have hC : inC B (A η) (y η) = true :=
        inC_mono_node B B _ _ _ hBC (fun v hv hn hvlt => hq2 v hv (hBF.of_mem_subs hv) hn hvlt)
          (fun v hv _ hvB => lt_transY (hBF.of_mem_subs hv) hBF (hAF η hη hησ) hvB hq1)
      refine ⟨η, hη, hηξ, ?_⟩
      rw [hy η hη hησ] at hC ⊢
      exact (lt_xi_xi0 (Lt.ne hq1)).mpr (Or.inl ⟨hq1, hC⟩)
    · subst e; exact absurd hxlt (Lt.irrefl _)
    · have hne : B ≠ A ξ := fun e => by
        rw [e] at hAB; exact Lt.irrefl _ hAB
      rcases (lt_xi_xi0 hne).mp hxlt with ⟨hBA, -⟩ | ⟨-, hn⟩
      · exact absurd hBA (Lt.asymmY hAξ hBF hAB)
      · exact done0 _ (hhard _ B hx hBF (Or.inr hAB) hn)
  | Psi κ β =>
    have hP := hx.psi
    have hκF := hP.piF
    have hlκ : lev κ = lev (Tm.Xi m (A ξ)) := by
      simpa [lev] using hlx
    rcases triY hκF hπF with hκπ | e | hπκ
    · have hne := Lt.ne hκπ
      have hnlt := Lt.asymmY hκF hπF hκπ
      have hb := (lt_psi_psi_ltT hlκ hne hnlt).mp hlt'
      have hκV : Lt κ (base (y ξ)) := by
        rcases hP.tgt with rfl | ⟨c, rfl, hs⟩ | ⟨k, δ, rfl⟩
        · exact (lt_om_OF' hOF hV1).mpr (zero_lt (by rw [hV]; intro e; cases e))
        · have hcF := hκF.om.1
          rw [← hV] at hb
          exact (lt_om_OF' hOF hV1).mpr ((baseOf_om_OF hcF hs hOF hVF).mp hb)
        · simp only [lev] at hlκ
          subst hlκ
          rw [hV]
          exact (lt_xi_psi_iff (n := k) rfl).mpr ⟨by rw [swapY hκF hπF, hκπ]; rfl, hb⟩
      obtain ⟨η, hη, hηξ, hκη⟩ := ih κ (by simp only [Tm.size]; omega) hκF hκV
      exact ⟨η, hη, hηξ, lt_transY hx hκF (hyF' η hη hηξ) (lt_psi_targetY hx) hκη⟩
    · subst e
      have hβ := le_of_lt_succT hP.aF hAξ (lt_psi_psi_same.mp hlt')
      exact absurd (hP.act m _ rfl) (not_lt_of_leY hP.aF hAξ hβ)
    · have hne : κ ≠ _ := fun e => Lt.ne hπκ e.symm
      have hb := (lt_psi_psi_gtT hlκ hne hπκ).mp hlt'
      cases hk : ltB (kTerm (m - 1)) (.Psi κ β) with
      | false =>
        have hle := le_of_not_ltY (wnf_kTerm _) hx (fun h => by rw [ltB_iff.mpr h] at hk; cases hk)
        exact done0 _ (lt_of_le_of_ltY hx (wnf_kTerm _) hy0F hle F.bot)
      | true =>
        cases hc : inC (A ξ) (A ξ)
            (.Psi κ β) with
        | true =>
          exfalso
          rw [(baseOf_xi_iff m _ _).mpr ⟨ltB_iff.mp hk, hc⟩] at hb
          cases hb
        | false => exact done0 _ (hhard _ _ hx hAξ (Le.refl _) hc)


/-- `Ξ_m` の族 `y(η) = Ξ_m(pre ⊕ R[η])`（種なし）は極限の添字 `ξ` で連続：`x < Ψ_{Ξ_m(A_ξ)}(A_ξ + 1)` なら、
    ある `η < ξ` で `x < y(η)` -/
theorem famXi_cont {m : Nat} {q σ R : Tm} {P : Option Tm} {pre rest : List Tm} {y : Tm → Tm}
    (G : XG m q .zero pre rest R) (hRi : BigInv R σ) (F : FamBig m q P σ y)
    (hy : ∀ η, WNF η → Lt η σ → y η = .Xi m (oadd (ofSummands pre) (fundBig R η)))
    (hfront : ∀ f, f ∈ fr (.M m) q → Lt f (y .zero))
    {ξ : Tm} (hξ : WNF ξ) (hlim : isLimIdx ξ = true) (hξσ : Lt ξ σ) (hRc : ContAt (fundBig R) ξ) :
    ∀ x, WNF x → Lt x (base (y ξ)) → ∃ η, WNF η ∧ Lt η ξ ∧ Lt x (y η) := by
  have hm := G.hm
  have hσF := F.σF
  have hRP := hRi.props
  have hl := (isLimIdx_iff ξ).mp hlim
  have h0ξ : Lt .zero ξ := zero_lt (fun e => hl (Or.inl e))
  have h0σ : Lt .zero σ := F.pos
  have hxF : ∀ η, WNF η → Lt η σ → WNF (fundBig R η) := fun η hη hησ => hRP.nf η hη hησ
  have hAF : ∀ η, WNF η → Lt η σ → WNF (oadd (ofSummands pre) (fundBig R η)) :=
    fun η hη hησ => wnf_oadd G.hpreF (hxF η hη hησ)
  have hxa : ∀ η, WNF η → Lt η σ →
      xa pre .zero (fundBig R η) = oadd (ofSummands pre) (fundBig R η) := by
    intro η hη hησ
    simp only [xa]
    rw [zero_nsum _ (hxF η hη hησ)]
  have hy0F := F.F .zero WNF.zero h0σ
  have hcut := Cut.of_wnf hy0F
  have hMF : WNF (.M m) := WNF.M' hm
  have hqF := G.hqF
  have hρF : WNF (.Xi m q) := G.ht
  -- `q ∈ C(q, y_0)`、`pre` と `R` は `C(A_η, y_0)`
  have hq0 : inC q q (y .zero) = true := inC_self_of_fr G.hqC hfront
  have hpreC : ∀ η, WNF η → Lt η σ → ∀ s, s ∈ pre ++ [R] →
      inC s (oadd (ofSummands pre) (fundBig R η)) (y .zero) = true := by
    intro η hη hησ s hs
    have h := G.pre_inC (hxF η hη hησ)
      (fun v hv hne hlt => hRi.gapP G.hRp η v hη hησ hv hne hlt) (hRi.pos η hη hησ) hq0 s hs
    rwa [hxa η hη hησ] at h
  -- `σ < y_0`
  have hσy0 : Lt σ (y .zero) := by
    have hC := hRi.σC _ _ hcut (hpreC .zero WNF.zero h0σ R (by simp))
    have e := hy .zero WNF.zero h0σ
    have hy0F' := hy0F
    rw [e] at hC hy0F' ⊢
    exact coll_xi0 hy0F' σ hσF hC (lt_transY hσF hρF hMF F.σρ (xi_lt_M q))
  -- `A_ξ ∈ C(A_ξ, y_0)`
  have hAC : inC (oadd (ofSummands pre) (fundBig R ξ)) (oadd (ofSummands pre) (fundBig R ξ))
      (y .zero) = true := by
    by_cases hA0 : oadd (ofSummands pre) (fundBig R ξ) = .zero
    · rw [hA0]; exact inC_zero _ _
    · refine inC_oadd G.hpreF (hxF ξ hξ hξσ)
        ((inC_ofSummands pre).mpr (fun s hs => hpreC ξ hξ hξσ s (List.mem_append_left _ hs))) ?_
      exact hRi.ub _ _ ξ (hAF ξ hξ hξσ) hA0 hcut hξ hξσ
        (inC_of_lt_cut hcut _ (wnf_base hσF hRi.σreg) (F.blt .zero WNF.zero h0σ))
        (hpreC ξ hξ hξσ R (by simp))
        (inC_of_lt_cut hcut _ hξ (lt_transY hξ hσF hy0F hξσ hσy0))
  -- `A_ξ ∉ C(g, x)`（`g ≥ A_ξ`）なら `x < y_0`
  have hhard : ∀ x g, WNF x → WNF g → Le (oadd (ofSummands pre) (fundBig R ξ)) g →
      inC (oadd (ofSummands pre) (fundBig R ξ)) g x = false → Lt x (y .zero) := by
    intro x g hx hg hAg hn
    rcases triY hx hy0F with h | e | h
    · exact h
    · exfalso
      subst e
      rw [inC_mono_g (hAF ξ hξ hξσ) (hAF ξ hξ hξσ) hg hAg hAC] at hn
      cases hn
    · exfalso
      have hC : inC (oadd (ofSummands pre) (fundBig R ξ)) g x = true :=
        inC_mono _ _ _ _ _ hAC
          (fun v hv hvlt => lt_transY ((hAF ξ hξ hξσ).of_mem_subs hv) hy0F hx hvlt h)
          (fun v hv hvlt => lt_of_lt_of_leY ((hAF ξ hξ hξσ).of_mem_subs hv) (hAF ξ hξ hξσ) hg hvlt hAg)
      rw [hC] at hn
      cases hn
  -- `A(·)` は `ξ` で連続
  have hAc : ContAt (fun η => oadd (ofSummands pre) (fundBig R η)) ξ :=
    contAt_oadd G.hpreF hξ hlim
      (fun η hη hle => hxF η hη (lt_of_le_of_ltY hη hξ hσF hle hξσ))
      (fun ζ η hζ hη hζη hle => hRP.mono ζ η hζ hη hζη (lt_of_le_of_ltY hη hξ hσF hle hξσ)) hRc
  exact famXi_contG hm hρF F (A := fun η => oadd (ofSummands pre) (fundBig R η)) hy hAF hξ hlim
    hξσ hAC (fun B hBX hBA _ => Or.inl (hAc B hBX.xi.2.1 hBA))

end MahloOCF.FS
/-- info: 'MahloOCF.FS.famXi_cont' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MahloOCF.FS.famXi_cont
