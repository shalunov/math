import IU13BHDecMove

namespace IU13B1.HullDecisions
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior

open IU13B1.Gap

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

variable (it : Iteration V P L T D₀)
    (oJ : V.Ordinal J) (sJ : V.sub J V.omegaTwo)
    (progress : Advances V P L A J) (ret : Retrieval V P L A)
    (pa : V.mem P A) (nw : V.Map w V.omega A)
    (cl : Reading.ClosedPrefixes V A) (ont : V.Onto w V.omega A)
include it oJ sJ progress ret pa nw cl ont in
theorem distinguished_path (start : Tile V P L A J i b F) (prepared : Prepared V P L A i b)
    (s : Distinguishes V P L A i F) :
    ∃ B S g, V.Map g V.omega S ∧ Rise.Record V (V.app g V.empty) V.empty i b F ∧
      ∀ n, V.mem n V.omega →
        (∃ j q U, Entry V P L A J B (V.app g n) n j q U ∧ Distinguishes V P L A j U) ∧
        Secure V P L J w (V.app g n) (V.app g (V.succ n)) := by
  obtain ⟨B₁,prod⟩ := V.cartesian P P
  let B := V.sUnion (V.pair F B₁)
  obtain ⟨S,dir⟩ := index V P L A J B
  obtain ⟨_,u⟩ := V.relate S S (push P (push L (push J (V.env w))))
    (fun e => Secure V (e 2) (e 3) (e 4) (e 5) (e 0) (e 1)) (by apply dSecure)
  change V.Rel S S _ (Secure V P L J w) at u
  obtain ⟨f,m,d⟩ := select u (by
    intro x y
    obtain ⟨n,_,_,_,⟨k,v,_,l,p⟩,sep⟩ := (dir _).mp y
    obtain ⟨j,q,C,k₀,k₁,ok,sep',k₂,R,rr,tt⟩ :=
      refine_move it oJ sJ progress ret pa nw cl ont (nw.2 _ v).1 l p sep prod
    let y₀ := V.ordered (V.succ n) (V.ordered j (V.ordered q C))
    have g : Rise.Record V y₀ (V.succ n) j q C := ⟨_,_,rfl,rfl,rfl⟩
    have h : V.sub C B := fun _ e => (union_iff _ _ _ _).mpr (.inr (k₀ _ e))
    exact ⟨_,(dir _).mpr ⟨_,_,_,_,⟨g,V.laws.infinity.1.2 _ v,h,k₁,ok⟩,sep'⟩,
      ⟨_,_,_,_,_,_,_,_,_,k,g,rfl,(nw.2 _ v).2,k₂⟩,_,_,_,_,_,_,_,_,_,k,g,rr,tt⟩)
  let x := V.ordered V.empty (V.ordered i (V.ordered b F))
  have y : Rise.Record V x V.empty i b F := ⟨_,_,rfl,rfl,rfl⟩
  have base := (dir x).mpr ⟨_,_,_,_,⟨y,V.laws.infinity.1.1,
    fun _ e => (union_iff _ _ _ _).mpr (.inl e),start,prepared⟩,s⟩
  obtain ⟨g,v,n⟩ := V.iterate m base
  have initial : Rise.Record V (V.app g V.empty) V.empty i b F := by rwa [map_at v n.1]
  have next (l) (k : V.mem l V.omega) : Secure V P L J w (V.app g l) (V.app g (V.succ l)) := by
    rw [V.run_eval m v n _ k]
    exact d _ (v.2 _ k).1
  have index : ∀ l, V.mem l V.omega → ∃ t j q U, V.atPair g l t ∧ Rise.Record V t l j q U := by
    refine V.induct (V.env g) (fun e => ∃ t j q U, V.atPair (e 1) (e 0) t ∧ Rise.Record V t (e 0) j q U)
      (by unfold Rise.Record; int16410) ⟨_,_,_,_,n.1,y⟩ ?_
    rintro l k ⟨t,j,q,U,e,h⟩
    change V.atPair g l t at e
    rw [←map_at v e] at h
    obtain ⟨_,_,_,r,_⟩ := march_step nw h (next _ k).1
    exact ⟨_,_,_,_,(v.2 _ (V.laws.infinity.1.2 _ k)).2,r⟩
  refine ⟨B,S,g,v,initial,fun l k => ⟨?_,next l k⟩⟩
  obtain ⟨_,_,_,_,e,h⟩ := index l k
  rw [←map_at v e] at h
  obtain ⟨m,_,_,_,r⟩ := (dir _).mp (v.2 _ k).1
  obtain rfl := (record_uniq h r.1.1).1
  exact ⟨_,_,_,r⟩

include it oJ sJ progress ret pa nw cl ont in
theorem distinguished_trail (start : Tile V P L A J i b F) (prepared : Prepared V P L A i b)
    (s : Distinguishes V P L A i F) :
    ∃ B f g h, Trail V P L A J w f g h B ∧ Guards V P L f g h ∧
      (∀ n, V.mem n V.omega → Prepared V P L A (V.app f n) (V.app g n)) ∧
      (∀ n, V.mem n V.omega → Distinguishes V P L A (V.app f n) (V.app h n)) ∧
      V.app f V.empty = i ∧ V.app g V.empty = b ∧ V.app h V.empty = F := by
  obtain ⟨B,S,r,m,e,u⟩ := distinguished_path it oJ sJ progress ret pa nw cl ont start prepared s
  obtain ⟨f,g,h,mf,mg,mh,data⟩ := coordinates m (fun _ l => by obtain ⟨_,_,_,z,_⟩ := (u _ l).1;exact ⟨_,_,_,z⟩) sJ
  have read (n) (v : V.mem n V.omega) := (data n v).1
  have split (n) (m : V.mem n V.omega) :
      Distinguishes V P L A (V.app f n) (V.app h n) := by
    obtain ⟨_,_,_,z,l⟩ := (u _ m).1
    obtain ⟨_,rfl,_,rfl⟩ := record_uniq (read _ m) z.1
    exact l
  refine ⟨B,f,g,h,⟨mf,mg,mh,fun _ l => (data _ l).2.2.2.1,?_⟩,?_,
    fun _ l => (data _ l).2.2.2.2,split,(record_uniq (read _ V.laws.infinity.1.1) e).2⟩
  · intro n v
    obtain ⟨_,_,_,t,j⟩ := march_step nw (read _ v) (u _ v).2.1
    obtain ⟨_,rfl,rfl,rfl⟩ := record_uniq (read _ (V.laws.infinity.1.2 _ v)) t
    exact j
  intro n v
  obtain ⟨_,_,_,_,_,_,_,_,_,e₁,e₂,c',t⟩ := (u _ v).2.2
  obtain ⟨_,_,_,rfl⟩ := record_uniq (read _ v) e₁
  obtain ⟨_,rfl,rfl,_⟩ := record_uniq (read _ (V.laws.infinity.1.2 _ v)) e₂
  exact ⟨_,c',t⟩


end IU13B1.HullDecisions
