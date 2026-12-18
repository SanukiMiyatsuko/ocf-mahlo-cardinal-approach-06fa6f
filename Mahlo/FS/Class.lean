/-! 基本列の公理。

`Cof` は共終数の型：`0`、後者、`ω`、正則項 `σ`（添字は `σ` 未満の元）。`big` の場合の公理は、基本列が元の
項より小さいこと（`big_lt`）、添字について狭義単調であること（`big_mono`）、共終であること（`big_cof`）、
共終数が正則であること（`big_regular`：共終数の共終数は自分自身）、共終数が元以下であること（`big_dom_le`）、
添字が列の項以下であること（`big_le_fund`）。最後の 2 つは `big_lt`・`big_mono` と整礎性から出る
（`Well_Order.le_of_strictMono`・`Well_Order.le_of_strictMono_lt`）。`omega` の場合は、それに加えて
Bachmann 性（`omega_bachmann`）を課す。`Z` は最小元（`zero_least`。他の公理のもとで、共終数が正則項の列の
添字の集合が空でないことと同値）。共終数が正則項の列は極限の添字で連続（`big_cont`）で、`big_mono` と合わせて
基本列 `a[·]` は添字の正規関数になる。 -/

class Well_Order (A : Type) [LT A] where
  lt_trans : ∀ a b c : A, a < b → b < c → a < c
  lt_total : ∀ a b : A, a < b ∨ b < a ∨ a = b
  lt_wf : WellFounded (fun a b : A => a < b)

theorem Well_Order.lt_irrefl {A : Type} [LT A] [Well_Order A] (a : A) : ¬ a < a := by
  intro h
  have key : ∀ x : A, Acc (fun a b : A => a < b) x → x ≠ a := by
    intro x hx
    induction hx with
    | intro x _ ih => intro e; subst e; exact ih x h rfl
  exact key a (Well_Order.lt_wf.apply a) rfl

instance (A : Type) [LT A] [Well_Order A] : LE A where
  le a b := a < b ∨ a = b

instance (A : Type) [DecidableEq A] [LT A] [DecidableLT A] [Well_Order A] : DecidableLE A :=
  fun a b => inferInstanceAs (Decidable (a < b ∨ a = b))

/-- `σ` 未満で狭義単調な `f` は `ξ ≤ f ξ` を満たす -/
theorem Well_Order.le_of_strictMono {A : Type} [LT A] [Well_Order A] (f : A → A) (σ : A)
    (hmono : ∀ ξ η, ξ < η → η < σ → f ξ < f η) : ∀ ξ, ξ < σ → ξ ≤ f ξ := by
  intro ξ
  induction ξ using (Well_Order.lt_wf (A := A)).induction with
  | _ ξ ih =>
  intro hξ
  rcases Well_Order.lt_total ξ (f ξ) with h | h | h
  · exact Or.inl h
  · exfalso
    have h1 : f ξ < σ := Well_Order.lt_trans _ _ _ h hξ
    have h3 := hmono (f ξ) ξ h hξ
    rcases ih (f ξ) h h1 with h2 | h2
    · exact Well_Order.lt_irrefl _ (Well_Order.lt_trans _ _ _ h2 h3)
    · rw [← h2] at h3; exact Well_Order.lt_irrefl _ h3
  · exact Or.inr h

/-- `σ` 未満で狭義単調で、値が全て `a` 未満の `f` があれば `σ ≤ a` -/
theorem Well_Order.le_of_strictMono_lt {A : Type} [LT A] [Well_Order A] (f : A → A) (σ a : A)
    (hmono : ∀ ξ η, ξ < η → η < σ → f ξ < f η) (hlt : ∀ ξ, ξ < σ → f ξ < a) : σ ≤ a := by
  rcases Well_Order.lt_total σ a with h | h | h
  · exact Or.inl h
  · exfalso
    rcases Well_Order.le_of_strictMono f σ hmono a h with h1 | h1
    · exact Well_Order.lt_irrefl _ (Well_Order.lt_trans _ _ _ h1 (hlt a h))
    · have h2 := hlt a h; rw [← h1] at h2; exact Well_Order.lt_irrefl _ h2
  · exact Or.inr h

/-- 共終数の型：`0`、後者、`ω`、正則項 `σ`（添字は `σ` 未満） -/
inductive Cof (A : Type) where
  | zero
  | one
  | omega
  | big (σ : A)
  deriving DecidableEq

/-- 基本列が満たす性質 -/
class FS (A : Type) [DecidableEq A] [LT A] [DecidableLT A] [Well_Order A] where
  fund : A → A → A
  dom : A → Cof A
  Z : A
  ofNat : Nat → A

  ofNat_zero : ofNat 0 = Z
  ofNat_dom : ∀ n, dom (ofNat (n + 1)) = .one
  ofNat_fund : ∀ n m, fund (ofNat (n + 1)) m = ofNat n

  zero_dom : dom Z = .zero
  zero_unique : ∀ a, dom a = .zero → a = Z
  zero_fund : ∀ n, fund Z n = Z
  zero_least : ∀ a : A, Z ≤ a

  succ_md : ∀ a n, dom a = .one → fund a n < a
  succ_cof : ∀ a n x, dom a = .one → x < a → x ≤ fund a n

  omega_lt : ∀ a n, dom a = .omega → fund a (ofNat n) < a
  omega_mono : ∀ a n, dom a = .omega → fund a (ofNat n) < fund a (ofNat (n + 1))
  omega_bachmann : ∀ a b n, dom a = .omega → fund a (ofNat n) < b → b < a →
    fund a (ofNat n) ≤ fund b (ofNat 0)
  omega_cof : ∀ a x, dom a = .omega → x < a → ∃ n, x ≤ fund a (ofNat n)

  big_lt : ∀ a σ ξ, dom a = .big σ → ξ < σ → fund a ξ < a
  big_mono : ∀ a σ ξ η, dom a = .big σ → ξ < η → η < σ → fund a ξ < fund a η
  big_cof : ∀ a σ x, dom a = .big σ → x < a → ∃ ξ, ξ < σ ∧ x ≤ fund a ξ
  big_regular : ∀ a σ, dom a = .big σ → dom σ = .big σ
  big_dom_le : ∀ a σ, dom a = .big σ → σ ≤ a
  big_le_fund : ∀ a σ ξ, dom a = .big σ → ξ < σ → ξ ≤ fund a ξ
  /-- 極限の添字での連続性：`ξ`（`0` でも後者でもない）について `x < a[ξ]` なら、ある `η < ξ` で `x < a[η]`。
      狭義単調性（`big_mono`）と合わせて、基本列 `a[·]` は添字の正規関数 -/
  big_cont : ∀ a σ ξ x, dom a = .big σ → ξ < σ → dom ξ ≠ .zero → dom ξ ≠ .one →
    x < fund a ξ → ∃ η, η < ξ ∧ x < fund a η
