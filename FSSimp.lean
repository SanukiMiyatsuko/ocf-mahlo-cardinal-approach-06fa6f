import Mahlo.FS.Seq
import Mahlo.FS.SeqS

/-! 基本列の総当たりの検査：大きさ `S` 以下の標準形を全て作り、FS の各性質（標準形・減少・単調・共終・
Bachmann）を確かめる。 -/

open MahloOCF MahloOCF.FS Tm

/-- `isNF` をメモ化版の比較でコンパイルし直したもの -/
def isNFF (t : Tm) : Bool :=
  match t with
  | zero => true
  | M n => n ≥ 1
  | plus a b =>
    isPrincipal a && b != zero && isNFF a && isNFF b &&
      (match summands b with
       | h :: _ => cmp h a != .gt
       | [] => false)
  | Om a => isNFF a && !(omegaFixed a)
  | Xi n a => n ≥ 1 && isNFF a && cmp a (succM n) != .gt && inC a a (M n)
  | Psi pi a =>
    isNFF pi && isNFF a && isRegTerm pi &&
      (match pi with
       | Xi _ d => cmp d a == .lt
       | _ => true) &&
      inC a a (Psi pi a)

def maxM : Nat := 2

/-- 大きさ `s` の標準形（大きさ `s` 未満の表 `tbl` から作る） -/
def genSize (tbl : Array (Array Tm)) (s : Nat) : Array Tm := Id.run do
  let mut out : Array Tm := #[]
  if s == 1 then
    out := out.push zero
    for n in [1:maxM+1] do
      out := out.push (M n)
    return out
  -- Om a, Xi n a
  for a in tbl[s-1]! do
    let t := Om a
    if isNFF t then out := out.push t
    for n in [1:maxM+1] do
      let t := Xi n a
      if isNFF t then out := out.push t
  -- plus a b, Psi p a
  for i in [1:s-1] do
    let j := s - 1 - i
    if j ≥ 1 then
      for a in tbl[i]! do
        if isPrincipal a then
          for b in tbl[j]! do
            if b != zero then
              let t := plus a b
              if isNFF t then out := out.push t
      for p in tbl[i]! do
        if isRegTerm p then
          for a in tbl[j]! do
            let t := Psi p a
            if isNFF t then out := out.push t
  return out

def genAll (S : Nat) : Array Tm := Id.run do
  let mut tbl : Array (Array Tm) := #[#[]]
  for s in [1:S+1] do
    tbl := tbl.push (genSize tbl s)
  let mut all : Array Tm := #[]
  for a in tbl do
    all := all ++ a
  return all

def lt' (a b : Tm) : Bool := cmp a b == .lt
def le' (a b : Tm) : Bool := cmp a b != .gt
/-- 部分項 -/
partial def subsT (t : Tm) : List Tm :=
  t :: (match t with
    | plus a b => subsT a ++ subsT b
    | Om a | Xi _ a => subsT a
    | Psi p a => subsT p ++ subsT a
    | _ => [])

/-! ### 手で選んだ種の項と、その基本列による閉包 -/

def nat' (n : Nat) : Tm := ofNatT n
def O (a : Tm) : Tm := Om a
def P (p a : Tm) : Tm := Psi p a
def add (a b : Tm) : Tm := oadd a b
def O0 : Tm := Om zero
def w : Tm := Psi O0 one
def e0 : Tm := Psi O0 O0
def M1 : Tm := M 1
def M2 : Tm := M 2
def M1p : Tm := succM 1
def X1 (a : Tm) : Tm := Xi 1 a
def X2 (a : Tm) : Tm := Xi 2 a

def seeds : List Tm :=
  let O1 := O one
  let O2 := O (nat' 2)
  let Ow := O w
  let OO := O O0
  [ nat' 3, w, add w one, add w w, O0, O1, O2, Ow, OO, O e0, O (add O0 one), O (add O0 w),
    e0, P O0 O1, P O0 Ow, P O0 OO, P O0 (add O0 one), P O0 (add O0 w), P O0 (add O0 O0), P O0 O2,
    P O1 zero, P O1 one, P O1 w, P O1 O0, P O1 O1, P O1 O2, P O1 (add O1 one), P O1 (add O1 O0),
    P O2 O2, P O0 (P O1 O1), P O0 (P O1 (P O2 O2)), P (O (nat' 2)) zero,
    M1, M2, M1p, add M1 M1, O (add M1 one), O (add M1 w), O (add M1 O0), O (add M1 M1),
    X1 zero, X1 one, X1 (nat' 2), X1 w, X1 O0, X1 O1, X1 (X1 zero), X1 M1, X1 (add M1 one),
    X1 (add M1 w), X1 (add M1 M1), X1 M1p, X1 (P M1p zero), X1 (P M1p one),
    P O0 M1, P O0 (X1 zero), P O0 M1p, P O0 (add M1p M1), P O0 (P M1p M1p), P O0 (add M1 one),
    P O0 (X1 M1p), P O1 M1, P O1 (X1 zero),
    P (X1 zero) one, P (X1 zero) (nat' 2), P (X1 zero) w, P (X1 zero) O0, P (X1 zero) O1,
    P (X1 zero) (X1 zero), P (X1 zero) M1, P (X1 zero) (add M1 one), P (X1 zero) M1p,
    P (X1 one) (nat' 2), P (X1 one) (nat' 3), P (X1 one) w, P (X1 (nat' 2)) (nat' 3),
    P (X1 w) (add w one), P (X1 w) (add w (nat' 2)), P (X1 w) (add w w), P (X1 w) O0,
    P (X1 O0) (add O0 one), P (X1 O0) (add O0 w), P (X1 O0) O1,
    P (X1 (X1 zero)) (add (X1 zero) one), P (X1 M1) (add M1 one), P (X1 M1) (add M1 w),
    P (X1 (add M1 one)) (add M1 (nat' 2)), P (X1 (add M1 one)) (add M1 (nat' 3)),
    P (X1 M1p) (add M1p one), P (X1 (add M1 M1)) (add (add M1 M1) one),
    P O0 (P (X1 zero) M1), P O0 (P (X1 (add M1 one)) (add M1 (nat' 2))),
    P (O (add (X1 zero) one)) zero, P (O (add (X1 zero) one)) (X1 zero), O (add (X1 zero) w),
    X2 zero, X2 M1, X2 M2, P (X2 zero) one, P O0 M2, P O0 (X2 zero), P (X2 M1) (add M1 one),
    P (X2 zero) M1, P (X1 zero) (P (X1 one) (nat' 2)) ]

/-- 基本列の項（`ω` 型は 0〜3 番目、`big` 型は小さい添字、後者は前者） -/
def children (small : Array Tm) (t : Tm) : List Tm :=
  match dom t with
  | .zero => []
  | .one => [fund t zero]
  | .omega => (List.range 4).map (fun n => fund t (ofNatT n))
  | .big σ => (small.filter (fun ξ => lt' ξ σ)).toList.map (fun ξ => fund t ξ)

def dedup (l : Array Tm) : Array Tm := Id.run do
  let mut seen : Std.HashMap Tm Unit := {}
  let mut out : Array Tm := #[]
  for t in l do
    if !seen.contains t then
      seen := seen.insert t ()
      out := out.push t
  return out

def seedSample (S0 D : Nat) : Array Tm := Id.run do
  let small := genAll S0
  let idxs : Array Tm := #[zero, one, nat' 2, w, O0, add O0 one, O (one), X1 zero, M1]
  let mut cur : Array Tm := (seeds.filter isNFF).toArray
  let mut acc : Array Tm := cur
  for _ in [0:D] do
    let mut nxt : Array Tm := #[]
    for t in cur do
      for c in children idxs t do
        nxt := nxt.push c
    nxt := dedup (nxt.filter isNFF)
    acc := acc ++ nxt
    cur := nxt
  let mut subs : Array Tm := #[]
  for t in acc do
    for s in subsT t do
      subs := subs.push s
  return dedup (small ++ acc ++ subs.filter isNFF)

/-! ### かぶせた項：列の項 `u` に `Ω`・`Ξ`・`Ψ` をかぶせた項を標本に加える。

列 `t[n]` の上限と `t` の間に項が残っていないか（共終性の穴）を見つけるため。 -/

/-- `u` にかぶせた項（標準形とは限らない） -/
def wraps (u : Tm) : List Tm :=
  let su := sc u
  let tg := (((subsT u).filter isRegTerm) ++ [O0, O one, O su, X1 u, X2 u]).eraseDups
  [O u, O su, X1 u, X2 u, su, oadd u u] ++ tg.flatMap (fun ρ => [P ρ u, P ρ su, P ρ zero])

/-- `t = Ψ_π(X)` のすぐ下の項：`X` の最後の加数 `R` の列の項（とそれにかぶせた項）`w` の `Ψ_π(pre + w)` -/
def nearPreds (idxs : Array Tm) (t : Tm) : List Tm :=
  match t with
  | Psi π X =>
    match (summands X).getLast? with
    | none => []
    | some R =>
      let pre := ofSummands (summands X).dropLast
      (children idxs R).flatMap (fun c =>
        (c :: wraps c).filterMap (fun w =>
          if isNFF w && lt' w R then some (Psi π (oadd pre w)) else none))
  | _ => []

/-- 種の項とその列の項（深さ `D`）、それらにかぶせた項、崩壊のすぐ下の項 -/
def wrapSample (S0 D : Nat) : Array Tm := Id.run do
  let small := genAll S0
  let idxs : Array Tm := #[zero, one, nat' 2, w, O0, add O0 one, O (one), X1 zero, M1]
  let mut cur : Array Tm := (seeds.filter isNFF).toArray
  let mut acc : Array Tm := cur
  for _ in [0:D] do
    let mut nxt : Array Tm := #[]
    for t in cur do
      for c in children idxs t do
        nxt := nxt.push c
    nxt := dedup (nxt.filter isNFF)
    acc := acc ++ nxt
    cur := nxt
  acc := dedup (small ++ acc)
  let mut out : Array Tm := acc
  for t in acc do
    for v in wraps t do
      if isNFF v then out := out.push v
    for v in nearPreds idxs t do
      if isNFF v then
        out := out.push v
        for v2 in [X1 v, X2 v, O v, O (sc v)] do
          if isNFF v2 then out := out.push v2
  out := dedup out
  let mut subs : Array Tm := #[]
  for t in out do
    for s in subsT t do
      subs := subs.push s
  return dedup (out ++ subs.filter isNFF)


def probeRegs : List Tm :=
  [O0, O one, O (nat' 2), O (add w one), X1 zero, X1 one, X1 w, X1 M1, X1 (add M1 one), X1 (add M1 M1),
   X1 M1p, X1 (P M1p zero), X1 (add M1 (P M1p zero)), X1 (add M1 w),
   X1 (P M1p (O one)), X1 (add M1 (O one)), X1 (P M1p (X1 zero)),
   M1p, X2 zero, X2 M1, X2 M2, X2 (add M2 one), M1, M2]

/-- `M_m` の族について閉じた点（`Ξ_m(w)`、`w ≥ M_m`） -/
def probeClosed : List Tm :=
  [X1 M1, X1 (add M1 one), X1 (add M1 M1), X1 M1p, X2 M2, X2 (add M2 one)]

/-- 大きな崩壊 `Ψ_σ(w)`（`w ≥ σ` など） -/
def probeBigs : List Tm := Id.run do
  let mut out : List Tm := []
  for σ in probeRegs.filter isRegTerm do
    for a in [σ, add σ one, add σ (nat' 2), add σ σ, add σ w, O (add σ one), add M1 one, add M2 one, M1, M2,
        M1p, add M1p one, add (P M1p (O one)) σ, add (P M1p (O one)) one] do
      let k := P σ a
      if isNFF k then out := out ++ [k]
  return out

/-- 崩壊先の候補（大きな崩壊を含む） -/
def probePis : List Tm := Id.run do
  let mut out : List Tm := probeRegs.filter isRegTerm
  for k in probeBigs ++ probeClosed do
    for p in [O (sc k), O (sc (add k k)), X1 k, X1 (sc k), X2 k, X2 (sc k), X1 (add M1 k), X2 (add M2 k),
        O (sc (add k w))] do
      if isNFF p && isRegTerm p then out := out ++ [p]
  return out

/-- 引数の候補 -/
def probeArgs : List Tm := Id.run do
  let mut out : List Tm := []
  for σ in probeRegs do
    for a in [σ, add σ σ, add one σ, add w σ, O (add σ one), P O0 σ, add M1 σ, add (add M1 M1) σ,
        add M1p σ, add (P M1p zero) σ, add (P M1p (O one)) σ, add M2 σ] do
      if isNFF a then out := out ++ [a]
  for k in probeBigs do
    for a in [k, add k one, add k k, O (sc k), add k w] do
      if isNFF a then out := out ++ [a]
  return out ++ [one, nat' 2, w, add w one, M1, add M1 one, add M1 M1, M1p]


def dedupL (l : List Tm) : List Tm := (dedup l.toArray).toList

/-- Bachmann 性の候補 `b`：部分項・降下列・`Ω`・`Ξ`・崩壊の引数の差し替え（`ω` 系の「悪い点」を混ぜる） -/
def bachCands (t x y : Tm) : List Tm := Id.run do
  let base := dedupL (subsT t ++ subsT x ++ subsT y)
  let mut extra : List Tm := [one, nat' 2, w, add w one, O0]
  for u in base do
    match u with
    | Psi (Om c) a =>
      if c != zero then extra := extra ++ [Psi (Om c) w, Psi (Om c) (add a w), Psi (Om c) (sc a)]
    | _ => pure ()
  let pool0 := dedupL (base ++ extra)
  let pool := dedupL (pool0 ++ pool0.map (fun d => Om d) ++ pool0.map (fun d => Om (sc d)))
  let mut out : List Tm := []
  let mut dd := y
  for _ in [0:40] do
    out := dd :: out
    dd := fund dd zero
  for d in pool do
    out := Om d :: Xi 1 d :: out
  for z in [x, y] do
    match z with
    | Psi π A =>
      let pre := ofSummands (summands A).dropLast
      for d in pool do
        out := Psi π (oadd A d) :: Psi π (oadd pre d) :: out
    | _ => pure ()
  return out

/-- A2 の反例の周りの特別な項 -/
def bachSpecial : List Tm := Id.run do
  let σ : Tm := Xi 1 zero
  let Pp : Tm := Psi σ (M 1)
  let γ : Tm := plus σ (plus Pp (plus one one))
  let S1 : Tm := Psi (Xi 1 (plus σ one)) γ
  let mut out : List Tm := []
  for c in [Psi (O (sc Pp)) (nat' 5), Psi (O (sc Pp)) w, Psi (O (sc Pp)) (add w one), Pp, Psi (O Pp) one] do
    for X in [plus S1 σ, σ, plus S1 (Xi 1 one), plus S1 (Xi 1 w)] do
      out := Psi (O (sc c)) X :: out
  return out


/-- 大きな正則項・閉じた点を使う崩壊の標本（`fstest probe` と同じ組）と、その列の項（深さ `D`） -/
def probeSample (D : Nat) : Array Tm := Id.run do
  let idxs : Array Tm := #[zero, one, nat' 2, w, O0, add O0 one, O one, X1 zero, M1, add M1 one]
  let E := P (O (sc M1)) (O one)
  let σ := X1 E
  let X := add E σ
  let a2 := P (X1 (sc (P σ X))) X
  let mut cur : Array Tm := #[a2]
  for π in probePis do
    for X in probeArgs do
      for X' in [X, sc X] do
        let t := P π X'
        if isNFF t then cur := cur.push t
  cur := dedup (cur ++ (bachSpecial.filter isNFF).toArray)
  let mut acc := cur
  for _ in [0:D] do
    let mut nxt : Array Tm := #[]
    for t in cur do
      for c in children idxs t do
        nxt := nxt.push c
    nxt := dedup (nxt.filter isNFF)
    acc := acc ++ nxt
    cur := nxt
  let mut subs : Array Tm := #[]
  for t in acc do
    for u in subsT t do
      subs := subs.push u
  return dedup (acc ++ subs.filter isNFF)

/-! ### 元の定義（`Seq.lean`）と単純化版（`SeqS.lean`）の比較 -/

def cofEq : Cof Tm → Cof Tm → Bool
  | .zero, .zero | .one, .one | .omega, .omega => true
  | .big a, .big b => a == b
  | _, _ => false

def cofStr : Cof Tm → String
  | .zero => "0" | .one => "1" | .omega => "ω" | .big σ => s!"big {repr σ}"

/-- 正則型の列の添字の候補（極限の添字を含む） -/
def idxPool (small : Array Tm) : Array Tm :=
  let special : List Tm :=
    [zero, one, nat' 2, nat' 5, w, add w one, add w w, e0, add e0 one, P O0 (add O0 one), O0, add O0 one,
     add O0 w, add O0 O0, P (O one) zero, O one, add (O one) w, O w, X1 zero, add (X1 zero) one,
     add (X1 zero) w, P (X1 zero) M1, X1 one, X1 w, M1, add M1 one, add M1 w, O (add M1 one), M1p,
     add M1p w, X1 M1, X1 M1p, X2 zero, M2, add M2 w]
  dedup ((special.filter isNFF).toArray ++ small)

structure Res where
  n : Nat := 0
  vals : Nat := 0
  nerr : Nat := 0
  errs : Array String := #[]

def Res.err (r : Res) (s : String) : Res :=
  let r := { r with nerr := r.nerr + 1 }
  if r.errs.size < 60 then { r with errs := r.errs.push s } else r

def cmpTerm (pool : Array Tm) (K : Nat) (r0 : Res) (t : Tm) : Res := Id.run do
  let mut r := { r0 with n := r0.n + 1 }
  let s := (info t).seq
  let s' := (S.info t).1
  if !cofEq s.dom s'.dom then
    r := r.err s!"dom: {repr t}: {cofStr s.dom} vs {cofStr s'.dom}"
    return r
  match s.dom with
  | .omega =>
    for n in [0:K+1] do
      r := { r with vals := r.vals + 1 }
      let a := s.nat n
      let b := s'.nat n
      if a != b then r := r.err s!"nat: {repr t} [{n}]: {repr a} vs {repr b}"
  | .big σ =>
    for ξ in pool do
      if lt' ξ σ then
        r := { r with vals := r.vals + 1 }
        let a := s.big ξ
        let b := s'.big ξ
        if a != b then r := r.err s!"big: {repr t} [{repr ξ}]: {repr a} vs {repr b}"
  | _ =>
    r := { r with vals := r.vals + 1 }
    if fund t zero != S.fund t zero then r := r.err s!"fund: {repr t}"
  return r

def runCmp (name : String) (ts : Array Tm) (pool : Array Tm) (K : Nat) : IO Bool := do
  let t0 ← IO.monoMsNow
  let r := ts.foldl (cmpTerm pool K) {}
  let t1 ← IO.monoMsNow
  IO.println s!"{name}: {r.n} 項、比べた値 {r.vals}、不一致 {r.nerr}（{t1 - t0} ms）"
  for e in r.errs.toList.take 20 do IO.println s!"  {e}"
  (← IO.getStdout).flush
  return r.nerr == 0


/-! ### 標本が通る分岐の集計（単純化版の記述の形） -/

def gLabel : S.Gen → String
  | .psi => "Ψ"
  | .xi _ => "Ξ"

def modeLabel : S.Mode → String
  | .canon _ => "canon" | .outM _ => "outM" | .outS => "outS" | .inside => "inside"

partial def shapes (s : S.SeqD) : List String :=
  match s with
  | .none => ["none"]
  | .one => ["one"]
  | .reg σ qs => s!"reg {match σ with | Tm.Xi _ _ => "Ξ" | Tm.Om _ => "Ω" | _ => "M"}" :: qs.flatMap (fun p => shapes p.2)
  | .add _ s => "add" :: shapes s
  | .om s => "om" :: shapes s
  | .mul _ => ["mul"]
  | .tower _ => ["tower"]
  | .shift s => "shift" :: shapes s
  | .app τ g pre R r e =>
    let lab := match r.dom with
      | .big σ => if lt' σ τ then "big<τ" else s!"diag {modeLabel (S.mode τ σ g pre R)}"
      | _ => "ω"
    s!"app {gLabel g} {lab}{if e == Tm.zero then "" else " e≠0"}" :: shapes r
  | .iapp _ g _ r _ s => s!"iapp {gLabel g} {match s.dom with | .big _ => "big" | _ => "ω"}" :: shapes r ++ shapes s

def census (ts : Array Tm) : IO Unit := do
  let mut m : Std.HashMap String Nat := {}
  for t in ts do
    for l in (shapes (S.info t).1).eraseDups do
      m := m.insert l (m.getD l 0 + 1)
  for (k, v) in m.toList.toArray.qsort (fun a b => a.1 < b.1) do
    IO.println s!"  {k}: {v}"

def main (args : List String) : IO UInt32 := do
  let S := (args.getD 0 "7").toNat!
  let S0 := (args.getD 1 "5").toNat!
  let D := (args.getD 2 "3").toNat!
  let K := (args.getD 3 "6").toNat!
  let PD := (args.getD 5 "0").toNat!
  let small := genAll 4
  let pool := idxPool small
  IO.println s!"添字の候補 {pool.size} 個"
  if args.getD 4 "" == "probe" then
    let ps := probeSample PD
    IO.println s!"大きな崩壊の標本 {ps.size} 項"
    census ps
    let _ ← runCmp s!"大きな崩壊の標本（深さ {PD}）" ps pool K
    return 0
  if args.getD 4 "" == "census" then
    IO.println "分岐の集計（その形を持つ項の個数）"
    census (genAll S ++ seedSample S0 D ++ wrapSample S0 D ++ probeSample PD)
    return 0
  let mut ok := true
  ok := (← runCmp s!"大きさ {S} 以下の全標準形" (genAll S) pool K) && ok
  ok := (← runCmp s!"種の項と列の項（大きさ {S0}・深さ {D}）" (seedSample S0 D) pool K) && ok
  ok := (← runCmp s!"かぶせた項（大きさ {S0}・深さ {D}）" (wrapSample S0 D) pool K) && ok
  ok := (← runCmp s!"大きな崩壊の標本（深さ {PD}）" (probeSample PD) pool K) && ok
  return if ok then 0 else 1
