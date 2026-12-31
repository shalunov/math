import MartinLR.Recovery.Array
import FirstJump.Internal.Shifted.Decode
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Chart RR.Internal.Consumer
variable {B : Real M} {H : Real M → Prop}

theorem refineD {p q : Γ → Real M} {l : Γ → N M} (n : Num A l) (a : RV A p) (b : RV A q) :
    D A (fun t => Refines (l t) (p t) (q t)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt n.up).imp (((bitD a.up i).eq (Num.const _)).imp
    ((bitD b.up i).eq (Num.const _)))

theorem closed_name (h : ¬ Names B c) :
    ∃ k, ∀ T a, Refines k B T → Agree c a k → ¬ Names T a := by
  obtain ⟨n,v⟩ := Classical.not_forall.mp (mt (chartCode B c).mpr h)
  obtain ⟨k,t⟩ := backward_fit (S n)
  refine ⟨plus k (S n),fun T a d e p => v ?_⟩
  let w := Cyl a (S n)
  have q := (agreeCyl (sample_mem w)).mono (le_of_lt (next n))
  have g := (chartCode _ _).mp p n
  have j := t B T (fun _ l => d _ (tll l (leP ..))) w ⟨_,rfl⟩ n (next _)
  rw [cyl_eq (e.mono (ll (le_of_lt (next _)) (leQ ..))),cyl_eq q]
  exact j (by rwa [←cyl_eq q])

def Within (b B m : Real M) (H : Real M → Prop) (n : N M) (c : Real M) :=
  ∀ r T s a, Agree b r n → Refines n B T → Agree m s n → Agree c a n →
    ¬(Allowed r T a ∧ Fiber H (join r a) s)

theorem withinD (b B m : Real M) (d : Region M H) : ChoiceDef M (Within b B m H) := by
  intro Γ A n c u p
  apply allR
  apply allR
  apply allR
  apply allR
  let r := (RV.view (V.last A)).up.up.up
  let T := (RV.view (V.last A.up)).up.up
  let s := (RV.view (V.last A.up.up)).up
  let a := RV.view (V.last A.up.up.up)
  let l := u.up.up.up.up
  apply D.imp (agreeD (RV.const _) r l)
  apply D.imp (refineD l (RV.const _) T)
  apply D.imp (agreeD (RV.const _) s l)
  apply D.imp (agreeD p.up.up.up.up a l)
  exact (((namesVarD T a).and (KvarD r T (evenD a))).and (d ((r.join a).join s))).neg

/-- Closed in the positive topology of the comparison record. The
additional allowed-name quantifier is eliminated by internal compactness. -/
theorem envelope_graph (d : EffectivelyClosed x H) (h : ¬Envelope b B H m) :
    ∃ k, ∀ r T s, Agree b r k → Refines k B T → Agree m s k → ¬Envelope r T H s := by
  have l (n) : Local n (Within b B m H n) := fun _ _ u o r T s a p q v e =>
    o r T s a p q v (fun i j => (u i j).trans (e i j))
  have g (i j) (t : i ≤ j) (c) (p : Within b B m H i c) : Within b B m H j c :=
    fun r T s a u w v z => p r T s a (u.mono t) (fun _ y => w _ (tll y t)) (v.mono t) (z.mono t)
  have e (c) : ∃ n, Within b B m H n c := by
    by_cases w : Names B c
    · by_cases v : K b (Names B) (evenPart c)
      · obtain ⟨U,_,q⟩ := d
        have y := not_not.mp fun z => h ⟨c,⟨w,v⟩,(q _).mpr z⟩
        obtain ⟨n,u⟩ := openO U 0 _ y
        exact ⟨n,fun _ _ _ _ t _ k i z =>
          (q _).mp z.2 (u _ (join_window (join_window t i) k))⟩
      obtain ⟨k,p⟩ := closed_graph v
      exact ⟨plus k (ev k),fun _ _ _ _ u e _ i z =>
        p _ _ _ (u.mono (leP ..)) (fun _ y => e _ (tll y (leP ..)))
          (split_agree (i.mono (leQ ..))).1 z.1.2⟩
    obtain ⟨k,p⟩ := closed_name w
    exact ⟨k,fun _ _ _ _ _ e _ i z => p _ _ e i z.1.1⟩
  obtain ⟨k,a⟩ := bounded_stage (withinD b B m (ec_region d)) l g e
  exact ⟨k,fun _ _ _ p q u ⟨c,t⟩ => a c _ _ _ _ p q u (fun _ _ => rfl) t⟩

theorem selected_envelope {g : Real M → Real M}
    (v : Selected P g) (p : Coordinates B) (d : EffectivelyClosed x H)
    (l : g y = present b B s) (h : ¬Envelope b B H m) :
    ∃ k, ∀ z b' T t m', Coordinates T → g z = present b' T t →
      Agree y z k → Agree m m' k → ¬Envelope b' T H m' := by
  obtain ⟨n,q⟩ := envelope_graph d h
  obtain ⟨k,a⟩ := decode_continuous p b s n
  refine ⟨plus k n,fun z b' T t m' f e r w => ?_⟩
  have j := v.continuous (r.mono (leP _ _))
  rw [l,e] at j
  have z' := a _ _ _ f j
  exact q _ _ _ z'.1 z'.2 (w.mono (leQ ..))

end MartinLR.Recovery
