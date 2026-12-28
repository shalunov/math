import LoomProject
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

def Recovers {E : ZFCModel.{0}} (j : Inclusion V E) (b P Q F : V.obj) (Y : Set V.obj)
    (t : E.obj) :=
  (∀ p, V.mem p F ↔ V.mem p P ∧ JoinsAt V j b p (V.ordered V.empty V.empty) t) ∧
  (∀ y, y ∈ Y ↔ V.mem y Q ∧ ∃ a, V.mem a P ∧ JoinsAt V j b a y t)

theorem from_register (r : FirstTrace.Roster V U X P) (w : Portion V U W.Q Q)
    (g : FirstMaster V U X P p F f (V.sUnion F)) (z : Generic (tripleOrder W) G)
    (m : V.sUnion F ∈ firstFilter V G) (o : V.Onto b V.omega U)
    {t : E.obj} (u : Transport e (Stream V b G) (SetOf E t)) :
    Recovers e b P Q F (OnSecond V Q (factor_first z) (secondFilter z)) t := by
  have hit (a y) (i : V.mem a P) (j : V.mem y U) :
      JoinsAt V e b a y t ↔ V.ordered a y ∈ G := by
    constructor
    · rintro ⟨n,_,v,h⟩
      obtain ⟨x,k,w⟩ := (u.2 _).mp h
      obtain rfl := e.inj _ _ w
      exact v ▸ k.2
    intro q
    obtain ⟨n,i₀,j₀⟩ := o _ (r.model.ordered ((r.entries _).mp i).1 j)
    exact ⟨n,i₀,j₀,(u.2 _).mpr ⟨_,⟨i₀,j₀.symm ▸ q⟩,rfl⟩⟩
  constructor
  · intro a
    have k (i : V.mem a P) :=
      (hit _ _ i (r.model.ordered r.model.empty r.model.empty)).trans
        ((first_null z (r.ok i)).trans (g.trace (factor_first z) m _ i))
    exact ⟨fun h => ⟨g.filter.sub _ h,(k (g.filter.sub _ h)).mpr h⟩,fun h => (k h.1).mp h.2⟩
  intro y
  constructor
  · intro h
    obtain ⟨a,i,k⟩ := (pair_projection r w g z m h.1).mp h
    exact ⟨h.1,_,i,(hit _ _ i ((w _).mp h.1).1).mpr k⟩
  rintro ⟨h,a,i,k⟩
  exact (pair_projection r w g z m h).mpr ⟨_,i,(hit _ _ i ((w _).mp h).1).mp k⟩

end IU13B2.Dyadic.InternalTree.Loom
