import MartinLR.Empirical
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Signed
open Classical Computes
open FirstJump.Coding.Internal
open RR.Internal.Rounding
universe u
variable {M : Model.{u}} {x y z : Real M} {a b d e i j n q w k l m p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z : Γ → Real M} {I J K : Γ → N M}
variable {f g : Fn M} {H : N M → Real M → N M → Fn M}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000

/-- Embed a general unit-box row in a small support. At resolution n + r
only the original 2^r entries are nonzero. Its unscaled integers are unchanged. -/
def pad (H : N M → Real M → N M → Fn M) (n : N M) (x : Real M) (q i : N M) :=
  if i < pow (IU823FO.cut q n) then H n x (IU823FO.cut q n) i else 0

theorem pad_read (b : i < pow q) : pad H n x (plus n q) i = H n x q i := by
  rw [pad,Exit.cut_plus,ite_eq_left b]

theorem pad_def (e : GridDef H) : GridDef (pad H) := by
  intro Γ A I J X i x q
  let u := Num.norm (V.last A)
  exact Num.cond (u.lt (powerD (q.cut i).up)) ((e i x (q.cut i)).up.call u) (Num.const 0)

theorem sum_pad (v : Inside f) (w : Inside g) (a : k ≤ l)
    (b : ∀ i, i < k → g i = f i) (c : ∀ i, k ≤ i → g i = 0) :
    accum g l = accum f k := by
  obtain ⟨r,rfl⟩ := apart a
  apply D.ind (r:=fun r => accum g (plus k r) = accum f k) _ _ _ r
  · exact (accumD w ((Num.const k).add (Num.norm (V.root M)))).eq (Num.const _)
  · rw [p0]; exact sum_eq w v b
  intro d h
  rw [ps,accum_s w,c _ (leP _ _),p0,h]

theorem pad_sum (e : GridDef H) (n : N M) (x : Real M) (q : N M) :
    accum (pad H n x (plus n q)) (pow (plus n q)) = accum (H n x q) (pow q) := by
  have p : GridDef (pad H) := pad_def e
  apply sum_pad (e.row n x q) (p.row n x (plus n q)) (show pow q ≤ pow (plus n q) from scale_order 1 (leQ n q)) (fun _ b => pad_read b)
  intro i h
  rw [pad,Exit.cut_plus,ite_eq_right (nlt h)]

theorem pad_dot (e : GridDef H) (n : N M) (x y : Real M) (q : N M) :
    dotp (plus n q) (pad H n x (plus n q)) (pad H n y (plus n q)) =
      dotp q (H n x q) (H n y q) := by
  have p : GridDef (pad H) := pad_def e
  apply sum_pad (mult_in (e.row _ _ _) (e.row _ _ _)) (mult_in (p.row _ _ _) (p.row _ _ _))
    (show pow q ≤ pow (plus n q) from scale_order 1 (leQ n q))
  · intro i b
    rw [pad_read b,pad_read b]
  intro i h
  simp only [pad,Exit.cut_plus,ite_eq_right (nlt h),times_zero]

theorem pad_weak (e : GridDef H) (v : Weak H) : Weak (pad H) := by
  intro n y z k
  obtain ⟨m,l⟩ := v n y z k
  refine ⟨m,fun x a => ?_⟩
  obtain ⟨d,h⟩ := l x a
  refine ⟨plus n d,fun q b => ?_⟩
  obtain ⟨r,rfl⟩ := apart b
  rw [add_assoc,pad_dot e,pad_dot e]
  have u := leQ n (plus d r)
  exact ll (h _ (leP d r)) (ll (stretch_mono _ (ll (stretch_mono _ (scale_order 1 u))
    (scale_order _ u))) (scale_order _ u))

theorem pad_majorant (e : GridDef H) (v : Weak H)
    (w : ∀ n x q i, i < pow q → H n x q i ≤ pow q) : Majorant (pad H) := by
  refine ⟨pad_def e,?_,?_,pad_weak e v⟩
  · intro n x q i _
    unfold pad
    split
    · exact ll (w _ _ _ _ ‹_›) (scale_order 1 (Radius.cut_small q n))
    exact zle _
  intro n x
  refine ⟨n,fun q b => ?_⟩
  obtain ⟨r,rfl⟩ := apart b
  rw [pad_sum e]
  apply ll (stretch_mono n (sum_box (e.row n x r) (w n x r)))
  rw [←stretch_assoc,comm r n]
  exact stretch_mono _ (scale_order 1 (leQ n r))

end MartinLR.Signed
