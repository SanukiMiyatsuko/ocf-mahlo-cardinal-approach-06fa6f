import Mahlo.FS.ContVK

/-! 基本列の連続性を全ての標準形へ：共終数が正則項 `σ` の列 `t[·]` は、`σ` 未満の極限の添字で連続。

ここでは崩壊以外の場合（正則項・和・`Ω`）を示し、崩壊の場合を仮定（`ContPsi`）として、項の大きさについての帰納法で
全ての標準形に広げる（`contInv_all`）。 -/

namespace MahloOCF.FS

open Tm

/-- 連続性の不変量：共終数が正則項 `σ` なら、`σ` 未満の極限の添字で列は連続 -/
def ContInv (t : Tm) : Prop :=
  ∀ σ, dom t = .big σ → ∀ ξ, WNF ξ → isLimIdx ξ = true → Lt ξ σ → ContAt (fundBig t) ξ

/-- `ξ` 以下で一致する関数へ連続性を移す -/
theorem contAt_congr {f g : Tm → Tm} {ξ : Tm} (hξ : WNF ξ)
    (h : ∀ η, WNF η → Le η ξ → f η = g η) (hc : ContAt f ξ) : ContAt g ξ := by
  intro x hx hlt
  rw [← h ξ hξ (Or.inl rfl)] at hlt
  obtain ⟨η, hη, hηξ, hxη⟩ := hc x hx hlt
  exact ⟨η, hη, hηξ, by rw [← h η hη (Or.inr hηξ)]; exact hxη⟩

/-- `b ⊕ η` は極限の添字で連続 -/
theorem contAt_oadd_id {b ξ : Tm} (hb : WNF b) (hξ : WNF ξ) (hlim : isLimIdx ξ = true) :
    ContAt (fun η => oadd b η) ξ :=
  contAt_oadd hb hξ hlim (fun _ h _ => h) (fun _ _ _ _ h _ => h) (contAt_id hξ hlim)

/-- `Ω_c`（`c` 極限）の列の項 `omIdx η (f η)` は、`f` が極限の添字 `ξ` で連続なら `ξ` で連続 -/
theorem contAt_omIdx {f : Tm → Tm} {ξ : Tm} (hlim : isLimIdx ξ = true)
    (hfξ : WNF (f ξ)) (hf : ∀ η, WNF η → Lt η ξ → WNF (f η)) (hc : ContAt f ξ) :
    ContAt (fun η => omIdx η (f η)) ξ := by
  intro x hx hlt
  have hl := (isLimIdx_iff ξ).mp hlim
  have h0 : Lt .zero ξ := zero_lt (fun e => hl (Or.inl e))
  change Lt x (omIdx ξ (f ξ)) at hlt
  rw [omIdx_lim hl] at hlt
  have hle : ∀ η, WNF η → Lt η ξ → ∀ e, WNF (.Om e) → Le e (f η) → Lt x (.Om e) →
      Lt x (omIdx η (f η)) :=
    fun η hη hηξ e he hef hxe => lt_of_lt_of_leY hx he (wnf_omIdx η (hf η hη hηξ)) hxe
      (om_le_omIdx η he (hf η hη hηξ) hef)
  cases hfx : omegaFixed (f ξ) with
  | true =>
    rw [omOf_fixed hfx] at hlt
    obtain ⟨η, hη, hηξ, hxη⟩ := hc x hx hlt
    exact ⟨η, hη, hηξ, lt_of_lt_of_leY hx (hf η hη hηξ) (wnf_omIdx η (hf η hη hηξ)) hxη
      (le_omIdx η (hf η hη hηξ))⟩
  | false =>
    have hO : omOf (f ξ) = .Om (f ξ) := by simp [omOf, hfx]
    have hOF : WNF (.Om (f ξ)) := hO ▸ wnf_omOf hfξ
    rw [hO] at hlt
    by_cases hz : f ξ = .zero
    · refine ⟨.zero, WNF.zero, h0, hle _ WNF.zero h0 (f ξ) hOF ?_ hlt⟩
      rw [hz]; exact zero_le _
    · by_cases hs : isSucc (f ξ) = true
      · obtain ⟨η, hη, hηξ, hpη⟩ := hc _ (wnf_pred hfξ) (pred_lt hfξ hs)
        have hle2 : Le (f ξ) (f η) := by
          have := succT_leY (wnf_pred hfξ) (hf η hη hηξ) hpη
          rwa [succT_pred hfξ hs] at this
        exact ⟨η, hη, hηξ, hle η hη hηξ _ hOF hle2 hlt⟩
      · obtain ⟨e, heF, hOe, hef, hxe⟩ := lt_om_lim hOF (fun h => h.elim hz hs) hx hlt
        obtain ⟨η, hη, hηξ, heη⟩ := hc e heF hef
        exact ⟨η, hη, hηξ, hle η hη hηξ e hOe (Or.inr heη) hxe⟩

/-- 列の性質から：`ξ < σ` 以下の添字での項の標準形と単調性 -/
theorem BigPropsF.nf_le {t σ : Tm} {f : Tm → Tm} (h : BigPropsF t σ f) {ξ : Tm} (hξ : WNF ξ)
    (hξσ : Lt ξ σ) : ∀ η, WNF η → Le η ξ → WNF (f η) :=
  fun η hη hle => h.nf η hη (lt_of_le_of_ltY hη hξ h.σF hle hξσ)

theorem BigPropsF.mono_le {t σ : Tm} {f : Tm → Tm} (h : BigPropsF t σ f) {ξ : Tm} (hξ : WNF ξ)
    (hξσ : Lt ξ σ) : ∀ ζ η, WNF ζ → WNF η → Lt ζ η → Le η ξ → Lt (f ζ) (f η) :=
  fun ζ η hζ hη hζη hle => h.mono ζ η hζ hη hζη (lt_of_le_of_ltY hη hξ h.σF hle hξσ)

theorem contInv_M {m : Nat} : ContInv (.M m) := by
  intro σ _ ξ hξ hlim _
  have e : fundBig (.M m) = fun η => oadd (base (.M m)) η := funext (fundBig_M m)
  rw [e]
  exact contAt_oadd_id (wnf_kTerm (m - 1)) hξ hlim

theorem contInv_xi {m : Nat} {q : Tm} (h : WNF (.Xi m q)) : ContInv (.Xi m q) := by
  intro σ _ ξ hξ hlim _
  have e : fundBig (.Xi m q) = fun η => oadd (base (.Xi m q)) η := funext (fundBig_xi m q)
  rw [e]
  exact contAt_oadd_id (wnf_base_xi h) hξ hlim

theorem contInv_om_reg {c : Tm} (h : WNF (.Om c)) (hs : omReg c) : ContInv (.Om c) := by
  intro σ _ ξ hξ hlim _
  have e : fundBig (.Om c) = fun η => oadd (base (.Om c)) η := funext (fundBig_om_reg hs)
  rw [e]
  exact contAt_oadd_id (wnf_base_om h hs) hξ hlim

theorem contInv_plus {a b : Tm} (h : WNF (.plus a b)) (hb : ContInv b) : ContInv (.plus a b) := by
  intro σ hd ξ hξ hlim hξσ
  obtain ⟨haF, hbF, -, -⟩ := h.plus
  rw [dom_plus] at hd
  have hP := ((inv_of b hbF).2 σ hd).props
  have e : fundBig (.plus a b) = fun η => oadd a (fundBig b η) := funext (fundBig_plus a b)
  rw [e]
  exact contAt_oadd haF hξ hlim (hP.nf_le hξ hξσ) (hP.mono_le hξ hξσ) (hb σ hd ξ hξ hlim hξσ)

theorem contInv_om_lim {c : Tm} (h : WNF (.Om c)) (hs : ¬ omReg c) (hc : ContInv c) :
    ContInv (.Om c) := by
  intro σ hd ξ hξ hlim hξσ
  rw [dom_om_lim hs] at hd
  have hP := ((inv_of c h.om.1).2 σ hd).props
  have e : fundBig (.Om c) = fun η => omIdx η (fundBig c η) := funext (fundBig_om_lim hs)
  rw [e]
  exact contAt_omIdx hlim (hP.nf ξ hξ hξσ)
    (fun η hη hηξ => hP.nf η hη (lt_transY hη hξ hP.σF hηξ hξσ)) (hc σ hd ξ hξ hlim hξσ)

/-- 崩壊の場合の連続性（真の部分項の連続性を使ってよい） -/
def ContPsi : Prop :=
  ∀ π X, WNF (.Psi π X) → (∀ u, u.size < (Tm.Psi π X).size → WNF u → ContInv u) → ContInv (.Psi π X)

/-- 崩壊の場合から、全ての標準形の列の連続性 -/
theorem contInv_all (hψ : ContPsi) : ∀ t : Tm, WNF t → ContInv t := by
  intro t
  induction t using size_induction with
  | h t ih =>
  intro ht
  cases t with
  | zero => intro σ hd; cases hd
  | M n => exact contInv_M
  | plus a b =>
    obtain ⟨-, hb, -, -⟩ := ht.plus
    exact contInv_plus ht (ih b (by simp only [Tm.size]; omega) hb)
  | Om c =>
    by_cases hs : omReg c
    · exact contInv_om_reg ht hs
    · exact contInv_om_lim ht hs (ih c (by simp only [Tm.size]; omega) ht.om.1)
  | Xi n d => exact contInv_xi ht
  | Psi π X => exact hψ π X ht (fun u hu huF => ih u hu huF)

end MahloOCF.FS
