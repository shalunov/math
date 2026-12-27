import G8111Trees

/-! Legal strategies on each parity, and the internal sets of their finite restrictions. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


def Turn (r : Prop) (n : N M) := hi (div2 n) = 0 ↔ r

theorem turn_even (r : Prop) (i : N M) : Turn r (ev i) ↔ r := by
  simp only [Turn,div_even,hi_cp,eq_self,true_iff]

theorem turn_odd (r : Prop) (i : N M) : Turn r (S (ev i)) ↔ ¬r := by
  simp only [Turn,div_odd,hi_cp,nz,false_iff]

theorem turnD (r : Prop) (v : Num C i) : D C (fun t => Turn r (i t)) := by
  have e := (((FnV.fixed (compDiv (fun _ : N M => 0)).1).call v).hi.eq (Num.const 0))
  by_cases h : r
  · exact e.congr (fun _ => by simp [Turn,h])
  exact e.neg.congr (fun _ => by simp [Turn,h])

def turns (T : Tree M) (r : Prop) (X : M.obj) :=
  Chart.part M T.nodes (fun h => Turn r (depth T h) ∧ M.mem (depth T h).v X)

theorem turnsD (T : Tree M) (r : Prop) (v : V C a) :
    V C (fun t => turns T r (a t)) :=
  let l := depthD T (V.last C)
  partD (P:=fun t h => Turn r (depth T h) ∧ M.mem (depth T h).v (a t))
    (V.const _) ((turnD r l).and (l.v.mem v.up))

theorem turns_iff (T : Tree M) (r : Prop) (X h : M.obj) :
    M.mem h (turns T r X) ↔ M.mem h T.nodes ∧ Turn r (depth T h) ∧ M.mem (depth T h).v X :=
  let l := depthD T (V.root M)
  Chart.part_spec ((turnD r l).and (l.v.mem (V.const X))) h

theorem turns_sub (T : Tree M) (r : Prop) (e : M.sub X Y) :
    M.sub (turns T r X) (turns T r Y) := by
  intro z t
  obtain ⟨u,w,v⟩ := (turns_iff _ _ _ _).mp t
  exact (turns_iff _ _ _ _).mpr ⟨u,w,e _ v⟩

def Legal (T : Tree M) (r : Prop) (X s : M.obj) :=
  Maps M (turns T r X) T.alphabet s ∧
  ∀ h, M.mem h (turns T r X) → M.mem (snoc h (depth T h) (read M s h)) T.nodes

def Strategy (T : Tree M) (r : Prop) (s : M.obj) := Legal T r M.omega s

theorem legalD (T : Tree M) (r : Prop) (u : V C a) (v : V C b) :
    D C (fun t => Legal T r (a t) (b t)) := by
  have l := turnsD T r u
  apply D.and (mapsD l (V.const _) v)
  apply D.all
  let w := V.last C
  exact (w.mem l.up).imp ((snocD w (depthD T w) (v.up.rd w)).mem (V.const _))

def stock (T : Tree M) (r : Prop) (X : M.obj) :=
  Chart.part M (box M T.nodes T.alphabet) (Legal T r X)

theorem stockD (T : Tree M) (r : Prop) (u : V C a) :
    V C (fun t => stock T r (a t)) :=
  partD (P:=fun t => Legal T r (a t)) (V.const _) (legalD T r u.up (V.last _))

theorem stock_iff (T : Tree M) (r : Prop) (X s : M.obj) :
    M.mem s (stock T r X) ↔ Legal T r X s := by
  unfold stock
  rw [Chart.part_spec (legalD T r (V.const X) (V.root M))]
  exact ⟨And.right,fun e => ⟨e.1.bound (fun _ t => ((turns_iff _ _ _ _).mp t).1),e⟩⟩

def trim (T : Tree M) (r : Prop) (s : M.obj) (n : N M) :=
  clip M (turns T r n.v) s

theorem trimD (T : Tree M) (r : Prop) (v : V C a) (w : Num C i) :
    V C (fun t => trim T r (a t) (i t)) := clipD (turnsD T r w.v) v

theorem trim_get (s : M.obj) (h : M.mem f (turns T r n.v)) :
    read M (trim T r s n) f = read M s f := clip_get _ h

theorem Legal.trimmed (e : Legal T r X s) (l : M.sub n.v X) :
    Legal T r n.v (trim T r s n) := by
  have b := turns_sub T r l
  refine ⟨e.1.clip b,fun h v => ?_⟩
  rw [trim_get _ v]
  exact e.2 _ (b h v)

theorem Legal.trim_trim (e : Legal T r X s) (l : M.sub n.v X) (b : m ≤ n) :
    trim T r (trim T r s n) m = trim T r s m := by
  have u := sub_of_le b
  apply ((e.trimmed l).trimmed u).1.ext (e.trimmed (n:=m) (fun z h => l z (u z h))).1
  intro z h
  rw [trim_get _ h,trim_get _ (turns_sub T r u _ h),trim_get _ h]

theorem here (h : M.mem f (turns T r X)) :
    M.mem f (turns T r (S (depth T f)).v) :=
  let e := (turns_iff _ _ _ _).mp h
  (turns_iff _ _ _ _).mpr ⟨e.1,e.2.1,next _⟩

theorem strategy_ext (e : Strategy T r s) (d : Strategy T r t)
    (a : ∀ n, trim T r s n = trim T r t n) : s = t := by
  apply e.1.ext d.1
  intro f h
  rw [← trim_get s (here h),a,trim_get _ (here h)]

def Obeys (r : Prop) (s p : M.obj) (X : M.obj) :=
  ∀ n : N M, M.mem n.v X → Turn r n → read M p n.v = read M s (cut p n)

def Follows (M : Model.{u}) (r : Prop) (s p : M.obj) := Obeys (M:=M) r s p M.omega

theorem obeysD (r : Prop) (u : V C a) (v : V C b) (w : V C c) :
    D C (fun z => Obeys (M:=M) r (a z) (b z) (c z)) := by
  let l := Num.norm (V.last C)
  apply D.allN
  exact (l.v.mem w.up).imp ((turnD r l).imp
    ((v.up.rd l.v).eq (u.up.rd (cutD v.up l))))

theorem Path.own (e : Path T p) (h : Turn r n) (t : M.mem n.v X) :
    M.mem (cut p n) (turns T r X) := by
  rw [turns_iff,e.depth_eq]
  exact ⟨e.2 n,h,t⟩

theorem compatible_iff (e : Path T p) (s : M.obj) (r : Prop) (m : N M) :
    Obeys (M:=M) r (trim T r s m) (cut p m) m.v ↔ Obeys (M:=M) r s p m.v := by
  unfold Obeys
  apply forall_congr'; intro i
  apply imp_congr_right; intro l
  apply imp_congr_right; intro w
  rw [cut_get p (show i < m from l),e.1.cut_cut (down m) (le_of_lt l),trim_get s (e.own w l)]

theorem follows_iff (e : Path T p) (r : Prop) (s : M.obj) :
    Follows M r s p ↔ ∀ m, Obeys (M:=M) r (trim T r s m) (cut p m) m.v := by
  simp only [compatible_iff e]
  exact ⟨fun a _ i _ => a i i.ok,fun a i _ => a (S i) i (next i)⟩

end IU8111DC.TreeGame
