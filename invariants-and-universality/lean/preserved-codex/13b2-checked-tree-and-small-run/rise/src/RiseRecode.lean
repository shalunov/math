import RiseCloneLaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}

def Recode (V : ZFCModel.{0}) (e T D p q i w : V.obj) :=
  ∃ u b S t, V.atPair q i u ∧ Bank13B2.Prefix V q i b ∧ (∀ z, V.mem z S ↔ V.atPair p i z) ∧
    Decor V e u S w ∧ Construction.Row V T i b w ∧ t = V.ordered w u ∧ Construction.Row V D i b t

theorem dRecode (V : ZFCModel.{0}) (e T D p q i w : Nat) :
    V.D (fun s => Recode V (s e) (s T) (s D) (s p) (s q) (s i) (s w)) := by
  unfold Recode Bank13B2.Prefix Decor
  apply ZFCModel.D.some
  repeat first | apply Construction.dRow | apply ZFCModel.D.atom | apply ZFCModel.D.atPair | apply ZFCModel.D.equal | apply ZFCModel.D.orderedEq
               | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.every | apply ZFCModel.D.either | apply ZFCModel.D.iff

theorem table_value (t : Construction.Row V T i b w) :
    V.mem w (children V (children V T)) := by
  have h : V.mem (V.ordered i w) (children V T) :=
    (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,t,
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩
  exact (V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,h,
    (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩

theorem recode_row (sys : System V P L T D₀ φ₀ ψ₀)
    (h : V.mem p P) (k : V.mem q P) (m : V.mem i V.omegaTwo) (w : support V q i) :
    ∃ v, V.mem v (children V (children V T)) ∧ Recode V V.empty T D₀ p q i v := by
  obtain ⟨v,b⟩ := w
  obtain ⟨x,r⟩ := prefix_exists V q i
  obtain ⟨S,t⟩ := V.cut (children V p) (push p (V.env i))
    (fun s => V.atPair (s 1) (s 2) (s 0)) (by int16410)
  have e (z) : V.mem z S ↔ V.atPair p i z := by
    refine (t _).trans ⟨fun u => u.2,?_⟩
    intro u
    exact ⟨(V.laws.union_spec _ _).mpr ⟨_,(V.laws.union_spec _ _).mpr ⟨_,u,
      (V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,(V.laws.pair_spec _ _ _).mpr (.inr rfl)⟩,u⟩
  obtain ⟨y,d⟩ := prefix_exists V p i
  obtain ⟨w,j,g,l⟩ := copy_row sys m (last_row sys.iter k r b) (S := S)
    (fun _ n => ⟨y,last_row sys.iter h d ((e _).mp n)⟩)
    (fun _ _ n z => ((sys.iter.conditions _).mp h).1.2.1 _ _ _ ((e _).mp n) ((e _).mp z))
  exact ⟨_,table_value g,v,x,S,_,b,r,e,j,g,rfl,l⟩

theorem recoded (sys : System V P L T D₀ φ₀ ψ₀) (h : V.mem p P) (k : V.mem q P) :
    ∃ d, graphCS V d ∧ (∀ i, support V d i ↔ support V q i) ∧
      ∀ i w, V.atPair d i w → Recode V V.empty T D₀ p q i w := by
  obtain ⟨I,m,sub,t⟩ := sys.iter.supports _ k
  obtain ⟨_,s⟩ := V.relate I (children V (children V T)) (push V.empty (push T (push D₀ (push p (V.env q)))))
    (fun s => Recode V (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1)) (by apply dRecode)
  change V.Rel I _ _ (Recode V V.empty T D₀ p q) at s
  obtain ⟨d,f,u⟩ := select s (fun i j => recode_row sys h k (sub i j) ((t _).mpr j))
  refine ⟨d,⟨?_,fun _ _ _ a b => (map_at f a).symm.trans (map_at f b),I,sub,m,?_⟩,?_,?_⟩
  · intro x l
    obtain ⟨_,_,e⟩ := f.1 _ l
    exact ⟨_,_,e⟩
  · rintro _ ⟨_,l⟩
    exact (pair_domain f l).1
  · exact fun i => ⟨fun ⟨_,l⟩ => (t _).mpr (pair_domain f l).1,fun n => ⟨_,(f.2 i ((t _).mp n)).2⟩⟩
  intro i w n
  rw [←map_at f n]
  exact u _ (pair_domain f n).1

end IU13B2.Dyadic.InternalTree.Rise
