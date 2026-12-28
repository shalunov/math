import LoomPositive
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

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

theorem signals_here (sys : System V P L T D₀ φ ψ)
    (l : Grid V π) (v : Workbook V φ θ P L π k Γ)
    (c : Encodes θ Printed) (d : Encodes ζ Rise.Light)
    (s : Cross.Stage V P L T D₀ Q R a) {A₀ A₁ : V.obj} (m : Mounted s Y X A₀ A₁)
    (g : Generic (internalOrder sys.iter.orderOn) G) (A : Stock (s.world g))
    (j : V.mem n V.omega) :
    Observed V ζ π Γ a n G ↔
      ∃ z ∈ s.active g A, MarkStem (s.world g) ((checkInclusion s.site (s.before g)).j k)
        z ((checkInclusion s.site (s.before g)).j n) := by
  obtain ⟨_,_,_,sheet,w⟩ := unpack v sys c s
  have z := (support_test sys g (blank sys.iter)).mpr (by
    rintro _ ⟨_,y⟩
    exact (V.laws.empty_spec _ y).elim)
  let E := s.world g
  let e := checkInclusion s.site (s.before g)
  have read (p) (y : p ∈ G) (x) (u : V.atPair p a x) :
      MarkStem E (e.j k) ((s.before g).name x) (e.j n) ↔
        ∃ i q, V.mem i V.omega ∧ Position V π V.empty V.empty V.empty n i ∧
          q ∈ G ∧ Yes V ζ Γ a x i q := by
    obtain ⟨q,h⟩ := prefix_exists V p a
    have q₀ := at_prefix sys.iter ((meeting_iff _).mp g) s.here s.left y h
    obtain ⟨_,_,r,u₀,o⟩ := at_prefix_entry s m g sheet A d z (g.valid _ y) h q₀.1 u
    have r₀ : Decoded V e G ζ Γ a x r := by
      refine ⟨u₀.1,fun i b => (u₀.2 i b).trans ?_⟩
      exact ⟨fun ⟨_,⟨k,t⟩,u⟩ => ⟨_,k,(w _ _ _ _).mpr ⟨t,u⟩⟩,
        fun ⟨_,k,u⟩ => ⟨_,⟨k,((w _ _ _ _).mp u).1⟩,((w _ _ _ _).mp u).2⟩⟩
    exact (positive_bit o ((digit e _).mpr ⟨_,j,rfl⟩)).trans (reported l r₀ n)
  constructor
  · rintro ⟨p,y,x,i,q,u,j₀,h,t,b⟩
    obtain ⟨p',p''⟩ := prefix_exists V p (V.succ a)
    have p₀ := at_prefix sys.iter ((meeting_iff _).mp g) s.next s.right y p''
    have f := (restrict_pair p'' _ _).mpr ⟨u,end_mem V a⟩
    obtain ⟨_,_,_,a₀,_⟩ := m.evaluated g A
    exact ⟨_,s.active_name g A a₀ p₀ f,(read _ y x u).mpr ⟨_,_,j₀,h,t,b⟩⟩
  rintro ⟨_,⟨p,u,x,h,t⟩,r⟩
  obtain ⟨i,q,j₀,g',l,b⟩ := (read p u.1 x h).mp (mark_step t r)
  exact ⟨p,u.1,x,i,q,h,j₀,g',l,b⟩

end IU13B2.Dyadic.InternalTree.Loom
