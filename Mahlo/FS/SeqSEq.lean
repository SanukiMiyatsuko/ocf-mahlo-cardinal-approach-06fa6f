import Mahlo.FS.Seq
import Mahlo.FS.SeqS

/-! 単純化した定義（`SeqS.lean`）と元の定義（`Seq.lean`）が、全ての項で同じ共終数と基本列を返すこと。

元の定義の列の記述 `SeqD` と単純化版の列 `S.Sq` の対応 `Sim`（共終数・`big`・`nat` が等しく、族が対応する）を、
項を下からたどる `info` について示す。 -/

namespace MahloOCF.FS

open Tm

mutual
/-- 列の記述と列の対応 -/
inductive Sim : SeqD → S.Sq → Prop
  | mk {d : SeqD} {s : S.Sq} : s.dom = d.dom → (∀ ξ, s.big ξ = d.big ξ) → (∀ n, s.nat n = d.nat n) →
      FamRel d.famOf s.fam → Sim d s

/-- 族の記述と族の閉包の対応 -/
inductive FamRel : Fam → Option (Tm → Option Tm → S.Sq) → Prop
  | none : FamRel .none Option.none
  | om : FamRel .om Option.none
  | xi {m : Nat} {q : Tm} {qs : DL} {qs' : S.DL} : SimL qs qs' → FamRel (.xi m q qs) (some (S.mahloVK m q qs'))

/-- 加数とその列の並びの対応 -/
inductive SimL : DL → S.DL → Prop
  | nil : SimL [] []
  | cons {a : Tm} {d : SeqD} {s : S.Sq} {l : DL} {l' : S.DL} : Sim d s → SimL l l' → SimL ((a, d) :: l) ((a, s) :: l')
end

namespace Sim

theorem dom {d : SeqD} {s : S.Sq} (h : Sim d s) : s.dom = d.dom := by cases h; assumption
theorem big {d : SeqD} {s : S.Sq} (h : Sim d s) : s.big = d.big := by cases h; funext ξ; simp_all
theorem nat {d : SeqD} {s : S.Sq} (h : Sim d s) : s.nat = d.nat := by cases h; funext n; simp_all
theorem fam {d : SeqD} {s : S.Sq} (h : Sim d s) : FamRel d.famOf s.fam := by cases h; assumption

theorem first {d : SeqD} {s : S.Sq} (h : Sim d s) : s.first = d.first := by
  unfold S.Sq.first SeqD.first; rw [h.dom, h.big, h.nat]; cases d.dom <;> rfl

end Sim

theorem sim_none : Sim .none S.noneS := .mk rfl (fun _ => rfl) (fun _ => rfl) .none

theorem sim_tower (G : Tm) : Sim (.tower G) (S.towerS G) := .mk rfl (fun _ => rfl) (fun _ => rfl) .none

theorem sim_mul (B : Tm) : Sim (.mul B 2) (S.mulS B) := .mk rfl (fun _ => rfl) (fun _ => rfl) .none

theorem sim_shift {d : SeqD} {s : S.Sq} (h : Sim d s) :
    Sim (.shift d) { s with nat := fun n => s.nat (n + 1) } :=
  .mk h.dom (fun ξ => by simp [SeqD.big, h.big]) (fun n => by simp [SeqD.nat, h.nat]) h.fam

/-! ### 並びの対応 -/

namespace SimL

theorem lastT : ∀ {l : DL} {l' : S.DL}, SimL l l' → S.lastT l' = FS.lastT l
  | [], _, h => by cases h; rfl
  | [_], _, h => by cases h with | cons _ t => cases t; rfl
  | _ :: b :: l, _, h => by
    cases h with
    | cons _ t =>
      cases t with
      | @cons a1 _ _ _ _ hd t' =>
        have := lastT (SimL.cons (a := a1) hd t')
        simpa [S.lastT, FS.lastT, List.getLast?_cons_cons] using this

theorem lastS : ∀ {l : DL} {l' : S.DL}, SimL l l' → Sim (FS.lastS l) (S.lastS l')
  | [], _, h => by cases h; exact sim_none
  | [_], _, h => by cases h with | cons hd t => cases t; simpa [S.lastS, FS.lastS] using hd
  | _ :: b :: l, _, h => by
    cases h with
    | cons _ t =>
      cases t with
      | @cons a1 _ _ _ _ hd t' =>
        have := lastS (SimL.cons (a := a1) hd t')
        simpa [S.lastS, FS.lastS, List.getLast?_cons_cons] using this

theorem preT : ∀ {l : DL} {l' : S.DL}, SimL l l' → S.preT l' = FS.preT l
  | [], _, h => by cases h; rfl
  | [_], _, h => by cases h with | cons _ t => cases t; rfl
  | a :: b :: l, _, h => by
    cases h with
    | cons _ t =>
      cases t with
      | @cons a1 _ _ _ _ hd t' =>
        have := preT (SimL.cons (a := a1) hd t')
        simp only [S.preT, FS.preT, List.dropLast_cons_cons, List.map_cons] at this ⊢
        rw [this]

theorem dropLast : ∀ {l : DL} {l' : S.DL}, SimL l l' → SimL l.dropLast l'.dropLast
  | [], _, h => by cases h; exact .nil
  | [_], _, h => by cases h with | cons _ t => cases t; exact .nil
  | _ :: b :: l, _, h => by
    cases h with
    | cons hd0 t =>
      cases t with
      | @cons a1 _ _ _ _ hd t' =>
        simpa [List.dropLast_cons_cons] using SimL.cons hd0 (dropLast (SimL.cons (a := a1) hd t'))

theorem takeWhile (p : Tm → Bool) : ∀ {l : DL} {l' : S.DL}, SimL l l' →
    SimL (l.takeWhile (fun s => p s.1)) (l'.takeWhile (fun s => p s.1))
  | [], _, h => by cases h; exact .nil
  | (a, _) :: l, _, h => by
    cases h with
    | cons hd t =>
      simp only [List.takeWhile_cons]
      cases p a with
      | true => exact .cons hd (takeWhile p t)
      | false => exact .nil

/-- 最後の要素で分ける -/
theorem getLast : ∀ {l : DL} {l' : S.DL}, SimL l l' →
    match l'.getLast?, l.getLast? with
    | some (R', r'), some (R, r) => R' = R ∧ Sim r r'
    | Option.none, Option.none => True
    | _, _ => False
  | [], _, h => by cases h; trivial
  | [_], _, h => by cases h with | cons hd t => cases t; exact ⟨rfl, hd⟩
  | _ :: b :: l, _, h => by
    cases h with
    | cons _ t =>
      cases t with
      | @cons a1 _ _ _ _ hd t' =>
        have := getLast (SimL.cons (a := a1) hd t')
        simpa [List.getLast?_cons_cons] using this

end SimL


/-! ### 補助の関数 -/

theorem col_eqS (σ δ : Tm) (k : Nat) : S.col σ δ k = col σ δ k := by cases σ <;> rfl

theorem adjOf_eqS (τ : Tm) (pre : List Tm) : S.adjOf τ pre = adjOf τ pre := by
  unfold S.adjOf adjOf; cases tailRaw (argR? τ) pre <;> rfl

theorem kNd_eqS (m : Nat) (X : Tm) : ∀ (k : Nat) (top : Bool) (z : Tm),
    2 * z.size + (if top then 0 else 1) < k → S.kNd m X top z = kNd m X top z := by
  intro k
  induction k with
  | zero => intro _ _ h; omega
  | succ k ih =>
    intro top z hk
    have ih' : ∀ top' z', 2 * z'.size + (if top' then 0 else 1) < 2 * z.size + (if top then 0 else 1) →
        S.kNd m X top' z' = kNd m X top' z' := fun top' z' h => ih top' z' (by omega)
    cases top <;> cases z <;> rw [S.kNd, kNd]
    all_goals (repeat rw [ih'])
    all_goals first
      | rfl
      | (intros; contradiction)
      | (simp only [Tm.size, ↓reduceIte, Bool.false_eq_true]; omega)
      | (simp only; cases kNd m X true _ <;> rfl)
      | skip
    case true.Xi j ζ =>
      simp only
      by_cases hj : j = m <;> simp only [hj, ne_eq, not_true, not_false_eq_true, ↓reduceIte]
      split <;> (try rfl)
      cases kNd m X false ζ <;> rfl

/-! ### 分割 -/

theorem sim_split (p : Tm → Bool) {l : DL} {l' : S.DL} (h : SimL l l')
    (F : List Tm → Tm → SeqD → SeqD) (G : List Tm → Tm → S.Sq → S.Sq) (d0 : SeqD) (s0 : S.Sq)
    (hF : ∀ pre R r r', Sim r r' → Sim (F pre R r) (G pre R r')) (h0 : Sim d0 s0) :
    Sim (match (match (l.takeWhile (fun s => p s.1)).getLast? with
          | none => none
          | some (R, r) => some ((l.takeWhile (fun s => p s.1)).dropLast.map Prod.fst, R, r)) with
         | some (pre, R, r) => F pre R r | none => d0)
      (match S.splitD p l' with | some (pre, R, r) => G pre R r | none => s0) := by
  have ht := SimL.takeWhile p h
  have hp := ht.preT
  have hg := ht.getLast
  simp only [S.splitD]
  generalize l.takeWhile (fun s => p s.1) = zs at ht hp hg ⊢
  generalize l'.takeWhile (fun s => p s.1) = zs' at ht hp hg ⊢
  simp only [FS.preT] at hp
  rw [hp]
  revert hg
  cases zs'.getLast? with
  | none => cases zs.getLast? with
    | none => intro _; exact h0
    | some _ => intro hg; exact hg.elim
  | some a' => cases zs.getLast? with
    | none => intro hg; exact hg.elim
    | some a =>
      obtain ⟨R', r'⟩ := a'; obtain ⟨R, r⟩ := a
      intro ⟨hR, hr⟩; subst hR; exact hF _ _ _ _ hr

/-! ### 近似 -/

/-- 近似の生成の対応：`Ψ_τ` では種 `P = 0`・調整 `c = e`、`Ξ_m` では調整 `c = 0`・種 `P = e` -/
def GR (τ : Tm) (g : Gen) (g' : Option Nat) (P c e : Tm) : Prop :=
  (g = .psi τ ∧ g' = none ∧ P = zero ∧ e = c) ∨ (∃ m, g = .xi m ∧ g' = some m ∧ c = zero ∧ e = P)

theorem ap_eq {τ : Tm} {g : Gen} {g' : Option Nat} {P c e : Tm} (hg : GR τ g g' P c e) (pre : List Tm) (x : Tm) :
    S.ap τ g' pre e x = g.ap (combine g pre c P x) := by
  rcases hg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl, rfl⟩ <;> rfl

theorem itr_congr {f f' : Nat → Tm → Tm} (hf : ∀ k γ, f k γ = f' k γ) (x : Tm) (n : Nat) :
    S.itr f x n = S.itr f' x n := by
  have : f = f' := funext fun k => funext fun γ => hf k γ
  rw [this]

section gam
variable (τ σ : Tm) (g : Gen) (pre : List Tm) (R : Tm) (r : SeqD) (c P : Tm)

theorem gam_succ (k : Nat) : gam τ σ g pre R r c P (k + 1) =
    if canonK σ g pre R then col σ (oadd (ofSummands pre) (r.big (gam τ σ g pre R r c P k))) k
    else if outsideMode τ σ g pre R then
      (match σ with
       | M _ => col σ (argOf τ σ g pre R r c P (gam τ σ g pre R r c P k)) k
       | _ => col σ (oadd (ofSummands pre) (oadd (adjOf σ pre) (r.big (gam τ σ g pre R r c P k)))) k)
    else g.ap (argOf τ σ g pre R r c P (gam τ σ g pre R r c P k)) := by
  cases σ
  case M m => exact gam.eq_3 τ g pre R r c P k m
  all_goals exact gam.eq_4 τ _ g pre R r c P k (fun _ h => by cases h)

theorem gam_canon (hc : canonK σ g pre R = true) (n : Nat) :
    gam τ σ g pre R r c P n =
      S.itr (fun k γ => col σ (oadd (ofSummands pre) (r.big γ)) k) (gam τ σ g pre R r c P 0) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [gam_succ]; simp only [hc, ↓reduceIte]; rw [ih]; rfl

theorem gam_outM (m : Nat) (hc : canonK (M m) g pre R = false) (ho : outsideMode τ (M m) g pre R = true) (n : Nat) :
    gam τ (M m) g pre R r c P n =
      S.itr (fun k γ => col (M m) (argOf τ (M m) g pre R r c P γ) k) zero n := by
  induction n with
  | zero => rw [gam.eq_1]; simp only [hc, ho, Bool.false_eq_true, ↓reduceIte]; rfl
  | succ k ih => rw [gam_succ]; simp only [hc, ho, Bool.false_eq_true, ↓reduceIte]; rw [ih]; rfl

theorem gam_outS (hσ : ∀ m, σ ≠ M m) (hc : canonK σ g pre R = false) (ho : outsideMode τ σ g pre R = true) (n : Nat) :
    gam τ σ g pre R r c P n =
      S.itr (fun k γ => col σ (oadd (ofSummands pre) (oadd (adjOf σ pre) (r.big γ))) k)
        (if validR σ (oadd (ofSummands pre) (r.big zero)) then zero
         else col σ (oadd (ofSummands pre) (oadd (adjOf σ pre) (r.big zero))) 0) n := by
  induction n with
  | zero =>
    rw [gam.eq_2 τ σ g pre R r c P (fun m h => hσ m h)]; simp only [hc, ho, Bool.false_eq_true, ↓reduceIte]; rfl
  | succ k ih =>
    rw [gam_succ]; simp only [hc, ho, Bool.false_eq_true, ↓reduceIte]; rw [ih]
    cases σ <;> first | exact absurd rfl (hσ _) | rfl

theorem gam_in (hc : canonK σ g pre R = false) (ho : outsideMode τ σ g pre R = false) (n : Nat) :
    gam τ σ g pre R r c P n =
      S.itr (fun _ γ => g.ap (argOf τ σ g pre R r c P γ)) (gam τ σ g pre R r c P 0) n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [gam_succ]; simp only [hc, ho, Bool.false_eq_true, ↓reduceIte]; rw [ih]; rfl

end gam


/-! ### 対角化 -/

/-- `σ` が `M` でないときの `S.diag` -/
theorem diag_nonM {τ σ : Tm} (hσ : ∀ m, σ ≠ M m) (g : Option Nat) (pre : List Tm) (R : Tm) (r : S.Sq) (e : Tm)
    (n : Nat) : S.diag τ σ g pre R r e n =
      if σ = τ then
        (if g.isNone then S.itr (fun _ γ => S.ap τ g pre e (r.big γ)) zero (n + 1)
         else S.itr (fun _ γ => S.ap τ g pre zero (r.big γ)) e (n + 1))
      else S.ap τ g pre e (r.big (S.itr
        (fun k γ => S.col σ (oadd (ofSummands pre) (oadd (S.adjOf σ pre) (r.big γ))) k)
        (if validR σ (oadd (ofSummands pre) (r.big zero)) then zero
         else S.col σ (oadd (ofSummands pre) (oadd (S.adjOf σ pre) (r.big zero))) 0) n)) := by
  cases σ <;> first | exact absurd rfl (hσ _) | (cases g <;> rfl)

theorem diag_eq {τ σ : Tm} {g : Gen} {g' : Option Nat} {pre : List Tm} {R : Tm} {r : SeqD} {r' : S.Sq}
    {P c e : Tm} (hg : GR τ g g' P c e) (hr : r'.big = r.big) (n : Nat) :
    S.diag τ σ g' pre R r' e n = g.ap (argOf τ σ g pre R r c P (gam τ σ g pre R r c P n)) := by
  by_cases hM : (match σ with | M _ => true | _ => false) = true
  · obtain ⟨m, rfl⟩ : ∃ m, σ = M m := by
      cases σ <;> first | exact ⟨_, rfl⟩ | exact absurd hM Bool.false_ne_true
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨m', rfl, rfl, rfl, rfl⟩
    · rw [show S.diag τ (M m) none pre R r' e n =
          (if leB (succM m) (oadd (ofSummands pre) R) then
            S.ap τ none pre e (r'.big (S.itr (fun k γ => S.col (M m) (S.arg none pre e (r'.big γ)) k) zero n))
          else S.ap τ none pre e (r'.big (S.itr (fun k γ => S.col (M m) (oadd (ofSummands pre) (r'.big γ)) k)
            (((S.frMax τ (S.kNd m (oadd (ofSummands pre) R) true)).filter
              (fun s => !ltB s (Xi m (oadd (ofSummands pre) (r'.big zero))))).getD zero) n))) from rfl]
      rw [hr]; simp only [col_eqS]
      by_cases hk : leB (succM m) (oadd (ofSummands pre) R) = true
      · have hc : canonK (M m) (.psi τ) pre R = false := by simp only [canonK, kOld, hk, Bool.not_true]
        have ho : outsideMode τ (M m) (.psi τ) pre R = true := by simp only [outsideMode, kOld, hk]
        simp only [hk, ite_true]
        rw [gam_outM _ _ _ _ _ _ _ _ hc ho]
        have hf : ∀ k γ, col (M m) (S.arg none pre e (r.big γ)) k =
            col (M m) (argOf τ (M m) (.psi τ) pre R r e zero γ) k := by
          intro k γ; simp only [argOf, hc, ho, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [itr_congr hf]; simp only [argOf, hc, ho, Bool.false_eq_true, ↓reduceIte]; rfl
      · have hc : canonK (M m) (.psi τ) pre R = true := by
          simp only [canonK, kOld, Bool.eq_false_iff.mpr hk, Bool.not_false]
        simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rw [gam_canon _ _ _ _ _ _ _ _ hc, gam.eq_1]
        simp only [hc, ↓reduceIte, argOf]
        have hN : S.frMax τ (S.kNd m (oadd (ofSummands pre) R) true) = kNeed m τ (oadd (ofSummands pre) R) := by
          unfold S.frMax kNeed
          have : S.kNd m (oadd (ofSummands pre) R) true = kNd m (oadd (ofSummands pre) R) true :=
            funext fun z => kNd_eqS m _ (2 * z.size + 1) true z (by simp)
          rw [this]
        rw [hN]; unfold kTop
        cases kNeed m τ (oadd (ofSummands pre) R) with
        | none => rfl
        | some s =>
          by_cases hs : ltB s (Xi m (oadd (ofSummands pre) (r.big zero))) = true
          · simp only [Option.filter, hs, Bool.not_true, ↓reduceIte, Bool.false_eq_true]; rfl
          · simp only [Option.filter, Bool.eq_false_iff.mpr hs, Bool.not_false, ↓reduceIte, Bool.false_eq_true]; rfl
    · have hc : canonK (M m) (.xi m') pre R = false := rfl
      have ho : outsideMode τ (M m) (.xi m') pre R = false := rfl
      rw [gam_in _ _ _ _ _ _ _ _ hc ho, gam.eq_1]
      simp only [hc, ho, Bool.false_eq_true, ↓reduceIte]
      have hf : ∀ (k : Nat) γ, S.ap τ (some m') pre zero (r'.big γ) = (Gen.xi m').ap (argOf τ (M m) (.xi m') pre R r zero e γ) := by
        intro k γ; simp only [argOf, hc, ho, seedOut, hr]; rfl
      rw [show S.diag τ (M m) (some m') pre R r' e n =
        S.itr (fun _ γ => S.ap τ (some m') pre zero (r'.big γ)) e (n + 1) from rfl]
      rw [itr_congr hf]; rfl
  · have hσ : ∀ m, σ ≠ M m := fun m h => by subst h; exact hM rfl
    have hc : ∀ g, canonK σ g pre R = false := by
      intro g; cases σ <;> first | exact absurd rfl (hσ _) | rfl
    have ho : ∀ g, outsideMode τ σ g pre R = (if σ = g.tgt?.getD τ then false else true) := by
      intro g; cases σ <;> first | exact absurd rfl (hσ _) | rfl
    have hg0 : ∀ g, gam τ σ g pre R r c P 0 = if canonK σ g pre R then zero
        else if outsideMode τ σ g pre R then
          (if validR σ (oadd (ofSummands pre) (r.big zero)) then zero
           else col σ (oadd (ofSummands pre) (oadd (adjOf σ pre) (r.big zero))) 0)
        else if seedOut g then zero else P := fun g => gam.eq_2 τ σ g pre R r c P (fun m h => hσ m h)
    rw [diag_nonM hσ]
    simp only [col_eqS, adjOf_eqS, hr]
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨m', rfl, rfl, rfl, rfl⟩
    · by_cases h : σ = τ
      · subst h
        have ho' : outsideMode σ σ (.psi σ) pre R = false := by
          rw [ho]; simp only [Gen.tgt?, Option.getD]; rfl
        simp only [ite_true, Option.isNone]
        rw [gam_in _ _ _ _ _ _ _ _ (hc _) ho', hg0]
        simp only [hc, ho', seedOut, Bool.false_eq_true, ↓reduceIte]
        have hf : ∀ (k : Nat) γ, S.ap σ none pre e (r.big γ) = (Gen.psi σ).ap (argOf σ σ (.psi σ) pre R r e zero γ) := by
          intro k γ; simp only [argOf, hc, ho', Bool.false_eq_true, ↓reduceIte, ite_self]; rfl
        rw [itr_congr hf]; rfl
      · have ho' : outsideMode τ σ (.psi τ) pre R = true := by
          rw [ho]; simp only [Gen.tgt?, Option.getD]; exact ite_eq_right h
        simp only [h, ite_false]
        rw [gam_outS _ _ _ _ _ _ _ _ hσ (hc _) ho']
        simp only [argOf, hc, ho', Bool.false_eq_true, ↓reduceIte]; rfl
    · by_cases h : σ = τ
      · subst h
        have ho' : outsideMode σ σ (.xi m') pre R = false := by
          rw [ho]; simp only [Gen.tgt?, Option.getD]; rfl
        simp only [ite_true, Option.isNone, Bool.false_eq_true, ↓reduceIte]
        rw [gam_in _ _ _ _ _ _ _ _ (hc _) ho', hg0]
        simp only [hc, ho', seedOut, Bool.false_eq_true, ↓reduceIte]
        have hf : ∀ (k : Nat) γ, S.ap σ (some m') pre zero (r.big γ) = (Gen.xi m').ap (argOf σ σ (.xi m') pre R r zero e γ) := by
          intro k γ; simp only [argOf, hc, ho', seedOut, Bool.false_eq_true, Bool.false_and, ↓reduceIte]; rfl
        rw [itr_congr hf]; rfl
      · have ho' : outsideMode τ σ (.xi m') pre R = true := by
          rw [ho]; simp only [Gen.tgt?, Option.getD]; exact ite_eq_right h
        simp only [h, ite_false]
        rw [gam_outS _ _ _ _ _ _ _ _ hσ (hc _) ho']
        simp only [argOf, hc, ho', Bool.false_eq_true, ↓reduceIte]; rfl

/-! ### 近似の列 -/

theorem sim_app {τ : Tm} {g : Gen} {g' : Option Nat} {pre : List Tm} {R : Tm} {r : SeqD} {r' : S.Sq}
    {P c e : Tm} (hg : GR τ g g' P c e) (hr : Sim r r') :
    Sim (.app τ g pre R r P c) (S.app τ g' pre R r' e) := by
  refine .mk ?_ ?_ ?_ ?_
  · simp only [S.app, SeqD.dom, hr.dom]; cases r.dom <;> rfl
  · intro ξ; simp only [S.app, SeqD.big, hr.big]
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl, rfl⟩ <;> rfl
  · intro n; simp only [S.app, SeqD.nat, hr.dom]
    cases hd : r.dom with
    | big σ => simp only; split
               · rfl
               · exact diag_eq hg hr.big n
    | _ => simp only; rw [hr.nat]; exact ap_eq hg _ _
  · simp only [S.app, SeqD.famOf]; exact hr.fam

theorem sim_iapp {τ : Tm} {g : Gen} {g' : Option Nat} {pre : List Tm} {R : Tm} {r : SeqD} {r' : S.Sq}
    {P c e : Tm} {d : SeqD} {s : S.Sq} (hg : GR τ g g' P c e) (hr : Sim r r') (hs : Sim d s) :
    Sim (.iapp g pre r P c d) (S.app τ g' pre R r' e (some s)) := by
  refine .mk ?_ ?_ ?_ ?_
  · simp only [S.app, SeqD.dom, hs.dom]; cases d.dom <;> rfl
  · intro ξ; simp only [S.app, SeqD.big, hr.big, hs.big]
    rcases hg with ⟨rfl, rfl, rfl, rfl⟩ | ⟨m, rfl, rfl, rfl, rfl⟩ <;> rfl
  · intro n; simp only [S.app, SeqD.nat, hr.big, hs.nat]; exact ap_eq hg _ _
  · simp only [S.app, SeqD.famOf]; exact hs.fam

/-! ### 族の閉包 -/

theorem sim_mk {m : Nat} {ceil : Tm} {pre : List Tm} {R : Tm} {r : SeqD} {r' : S.Sq} (s : Tm) (hr : Sim r r') :
    Sim (match mkApp ceil (.xi m) pre R r s zero with | some sq => sq | none => .tower s)
      (if s ≠ zero ∧ ltB s R = false then S.towerS s else S.app ceil (some m) pre R r' s) := by
  unfold mkApp
  by_cases h : s ≠ zero ∧ ltB s R = false
  · rw [ite_eq_left h, ite_eq_left h]; exact sim_tower s
  · rw [ite_eq_right h, ite_eq_right h]; simp only [Gen.tgt?]; exact sim_app (.inr ⟨m, rfl, rfl, rfl, rfl⟩) hr

theorem sim_mahloVK (m : Nat) (q : Tm) {qs : DL} {qs' : S.DL} (h : SimL qs qs') (ceil : Tm) (P : Option Tm) :
    Sim (mahloVK m q qs ceil P) (S.mahloVK m q qs' ceil P) := by
  unfold mahloVK S.mahloVK
  by_cases hq : q = zero
  · simp only [hq, ↓reduceIte]; exact sim_tower _
  simp only [hq, ↓reduceIte]
  by_cases hsq : isSucc q = true
  · simp only [hsq, ↓reduceIte, splitPosD]
    exact sim_split (leB ceil) h.dropLast _ _ _ _ (fun _ _ _ _ hr => sim_mk _ hr) (sim_tower _)
  simp only [hsq, Bool.false_eq_true, ↓reduceIte]
  rw [h.preT, h.lastT]
  have h0 : Sim (.app ceil (.xi m) (preT qs) (lastT qs) (lastS qs) zero zero)
      (S.app ceil (some m) (preT qs) (lastT qs) (S.lastS qs') zero) :=
    sim_app (.inr ⟨m, rfl, rfl, rfl, rfl⟩) h.lastS
  cases P with
  | none => exact h0
  | some p =>
    simp only
    rw [h0.first]
    by_cases h1 : ltB p (SeqD.first (.app ceil (.xi m) (preT qs) (lastT qs) (lastS qs) zero zero)) = true
    · simp only [h1, ↓reduceIte]; exact h0
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : SeqD.first (.app ceil (.xi m) (preT qs) (lastT qs) (lastS qs) zero zero) = p
    · simp only [h2, ↓reduceIte]; exact sim_app (.inr ⟨m, rfl, rfl, rfl, rfl⟩) (sim_shift h.lastS)
    simp only [h2, ↓reduceIte, splitGtD]
    exact sim_split (ltB p) h _ _ _ _ (fun _ _ _ _ hr => sim_mk _ hr) (sim_tower _)

theorem sim_famSeq {f : Fam} {f' : Option (Tm → Option Tm → S.Sq)} (h : FamRel f f') (ceil : Tm) (P : Option Tm) :
    Sim (famSeq f ceil P) (S.famSeq f' ceil P) := by
  cases h with
  | none => exact sim_none
  | om => exact sim_none
  | xi hq => exact sim_mahloVK _ _ hq ceil P

/-! ### 外に足す型の対角化の種 -/

theorem selfVis_eqS (x t : Tm) : S.selfVis x t = selfVis x t := by
  induction t <;> simp [S.selfVis, selfVis, *]

theorem maxColl_eqS (σ ub t : Tm) : S.maxColl σ ub t = maxCl (collOf σ) ub t := by
  induction t <;> simp [S.maxColl, maxCl, collOf, selfVis_eqS, maxOpt, *]

theorem a2Seed_eqS (j : Nat) (d π : Tm) :
    maxO (S.frMax π (fun e => S.maxColl (Xi j d) e e)) (base (Xi j d)) = a2Seed (Xi j d) π := by
  unfold a2Seed frCl S.frMax
  simp only [maxColl_eqS]
  cases (List.map (fun e => maxCl (collOf (Xi j d)) e e) (frB π π)).foldr maxOpt none with
  | none => simp [maxO, base, ltB, cmp, summands, cmpList]
  | some x => rfl

/-! ### 崩壊の列 -/

theorem sim_one : Sim .one { dom := .one } := .mk rfl (fun _ => rfl) (fun _ => rfl) .none

theorem sim_outFix {π : Tm} {pre : List Tm} {R : Tm} {r : SeqD} {r' : S.Sq} (c : Tm) (hr : Sim r r') :
    Sim (outFix (.app π (.psi π) pre R r zero c))
      (match r.dom with
       | .big σ@(Xi _ _) =>
         if (!ltB σ π && !decide (σ = π) &&
             ltB (Psi σ (oadd (ofSummands pre) R)) (Psi π (oadd (ofSummands pre) R))) = true then
           S.app π none pre R r' c (some (S.famSeq r'.fam σ (some (maxO (S.frMax π fun e => S.maxColl σ e e) (base σ)))))
         else S.app π none pre R r' c
       | _ => S.app π none pre R r' c) := by
  have h0 : Sim (.app π (.psi π) pre R r zero c) (S.app π none pre R r' c) := sim_app (.inl ⟨rfl, rfl, rfl, rfl⟩) hr
  unfold outFix
  cases hd : r.dom with
  | big σ =>
    simp only [hd]
    cases σ with
    | Xi j d =>
      have ho : outsideMode π (Xi j d) (.psi π) pre R = !decide (Xi j d = π) := by
        by_cases h : Xi j d = π <;> simp [outsideMode, Gen.tgt?, h]
      rw [ho]; dsimp only
      by_cases hc : (!ltB (Xi j d) π && !decide (Xi j d = π) &&
          ltB (Psi (Xi j d) (oadd (ofSummands pre) R)) (Psi π (oadd (ofSummands pre) R))) = true
      · rw [ite_eq_left hc, ite_eq_left hc, a2Seed_eqS]
        exact sim_iapp (.inl ⟨rfl, rfl, rfl, rfl⟩) hr (sim_famSeq hr.fam _ _)
      · rw [ite_eq_right hc, ite_eq_right hc]; exact h0
    | _ => exact h0
  | _ => simp only [hd]; exact h0

theorem sim_cseq (π : Tm) {πf : Fam} {pf : Option (Tm → Option Tm → S.Sq)} (hf : FamRel πf pf)
    (hx : ∀ m q qs, πf = .xi m q qs → ∃ m' q', π = Xi m' q') (X : Tm) {xs : DL} {xs' : S.DL}
    (h : SimL xs xs') : Sim (cseq π πf X xs) (S.cseq π pf X xs') := by
  unfold cseq S.cseq
  by_cases hX : X = zero
  · simp only [hX, ↓reduceIte]
    cases π with
    | Om c => by_cases hc : c = zero
              · simp only [hc, ↓reduceIte]; exact sim_one
              · simp only [hc, ↓reduceIte]; exact sim_mul _
    | _ => exact sim_none
  simp only [hX, ↓reduceIte]
  rw [h.preT, h.lastT, h.lastS.dom]
  cases hd : (lastS xs).dom
  case one =>
    simp only
    by_cases hv : validR π (pred X) = true
    · cases π with
      | Xi j d => simp only [hv, ↓reduceIte]; exact sim_famSeq hf _ _
      | _ => simp only [hv, ↓reduceIte]; exact sim_mul _
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      cases π with
      | Xi j d => exact sim_famSeq hf _ _
      | _ =>
        cases hf with
        | none => exact sim_none
        | om => exact sim_none
        | xi _ => obtain ⟨_, _, h⟩ := hx _ _ _ rfl; cases h
  all_goals
    unfold limitSeq mkApp
    simp only [Gen.tgt?, ne_eq, not_true_eq_false, false_and, ↓reduceIte, S.adjOf]
    have hO := fun c => sim_outFix (π := π) (pre := preT xs) (R := lastT xs) c h.lastS
    rw [hd] at hO
    cases ht : tailRaw (argR? π) (preT xs) <;>
      simp only [Option.any, Option.map, Option.getD, Bool.false_eq_true, ↓reduceIte]
    all_goals try exact hO _
    rename_i u
    by_cases hR : leB (lastT xs) u = true
    · simp only [hR, ↓reduceIte]; exact sim_none
    · simp only [hR, Bool.false_eq_true, ↓reduceIte]; exact hO _

/-! ### 項の解析と結論 -/

theorem info_fam_xiS (π : Tm) : ∀ m q qs, (info π).fam = .xi m q qs → ∃ m' q', π = Xi m' q' := by
  intro m q qs h; cases π <;> simp [info] at h ⊢

theorem sim_info : ∀ t : Tm, Sim (info t).seq (S.info t).1 ∧ SimL (info t).sums (S.info t).2 ∧
    FamRel (info t).fam (match t with | Xi _ _ => (S.info t).1.fam | _ => none)
  | zero => ⟨sim_none, .nil, .none⟩
  | M n =>
    have h : Sim (.reg (M n) (base (M n)) []) (S.regS (M n)) := .mk rfl (fun _ => rfl) (fun _ => rfl) .none
    ⟨h, .cons h .nil, .none⟩
  | plus a b =>
    have ia := sim_info a
    have ib := sim_info b
    have h : Sim (.add a (info b).seq)
        { (S.info b).1 with big := fun ξ => oadd a ((S.info b).1.big ξ), nat := fun n => oadd a ((S.info b).1.nat n) } :=
      .mk ib.1.dom (fun ξ => by simp [SeqD.big, ib.1.big]) (fun n => by simp [SeqD.nat, ib.1.nat]) ib.1.fam
    ⟨h, .cons ia.1 ib.2.1, .none⟩
  | Om c => by
    have ic := sim_info c
    have h : Sim (info (Om c)).seq (S.info (Om c)).1 := by
      simp only [info, S.info]
      by_cases hc : c = zero ∨ isSucc c = true
      · simp only [hc, ↓reduceIte]; exact .mk rfl (fun _ => rfl) (fun _ => rfl) .om
      · simp only [hc, ↓reduceIte]
        exact .mk ic.1.dom (fun ξ => by simp [SeqD.big, omIdx, ic.1.big]) (fun n => by simp [SeqD.nat, ic.1.nat])
          ic.1.fam
    exact ⟨h, .cons h .nil, .om⟩
  | Xi m q =>
    have iq := sim_info q
    have h : Sim (.reg (Xi m q) (base (Xi m q)) (info q).sums) (S.regS (Xi m q) (some (S.mahloVK m q (S.info q).2))) :=
      .mk rfl (fun _ => rfl) (fun _ => rfl) (.xi iq.2.1)
    ⟨h, .cons h .nil, .xi iq.2.1⟩
  | Psi π X => by
    have h := sim_cseq π (sim_info π).2.2 (info_fam_xiS π) X (sim_info X).2.1
    exact ⟨h, .cons h .nil, .none⟩

/-- 単純化した定義の共終数は元の定義と同じ -/
theorem dom_eqS (t : Tm) : S.dom t = dom t := (sim_info t).1.dom

/-- 単純化した定義の基本列は元の定義と同じ -/
theorem fund_eqS (t ξ : Tm) : S.fund t ξ = fund t ξ := by
  have h := (sim_info t).1
  simp only [S.fund, fund]
  rw [h.dom, h.big, h.nat]
  cases (info t).seq.dom <;> rfl

theorem fund_eqS' : S.fund = fund := funext fun t => funext fun ξ => fund_eqS t ξ
theorem dom_eqS' : S.dom = dom := funext dom_eqS

/-- info: 'MahloOCF.FS.fund_eqS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fund_eqS

end MahloOCF.FS
