import RelayAlignWord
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
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def alignedCert (V : ZFCModel.{0}) (P L A U f ρ w z a p K t : V.obj) :=
  ∃ b j l Q R X Y N τ B N' y, t = V.ordered N y ∧ y = V.ordered τ N' ∧ V.atPair ρ a b ∧ j = V.succ a ∧ l = V.succ b ∧
    Cut V P a Q ∧ Cut V P j R ∧ Cut V P b X ∧ Cut V P l Y ∧
    boundedRows V A X N ∧ boundedRows V Q X N ∧ rowData V A f X N τ ∧ Rise.Restricted V L X B ∧
    V.Rel A Y N' (oneSignal V A U R L a f τ X Y b B w z) ∧
    necessary V P L p (agrees V Q N K) ∧ necessary V P L p (agrees V R N' K)

theorem dAlignedCert (V : ZFCModel.{0}) [Countable V.obj] (P L A U f ρ w z a p K t : Nat) :
    V.D (fun s => alignedCert V (s P) (s L) (s A) (s U) (s f) (s ρ) (s w) (s z) (s a) (s p) (s K) (s t)) := by
  unfold alignedCert Cut early support Rise.Restricted ZFCModel.Rel
  repeat first | apply dOneSignal | apply dRowData | apply dBoundedRows | apply dAgree |
    apply D.succEq | apply D.atPair | apply D.atom | apply D.orderedEq | apply D.both |
    apply D.imp | apply D.every | apply D.some | apply D.iff

def cleanTables (V : ZFCModel.{0}) (P L A U f p K S : V.obj) :=
  ∀ a, V.mem a A → V.mem a V.omegaTwo →
  ∃ Q R X Y N τ B N', Cut V P a Q ∧ Cut V P (V.succ a) R ∧ Cut V P (V.app f a) X ∧
    Cut V P (V.succ (V.app f a)) Y ∧
    V.mem N S ∧ V.mem τ S ∧ V.mem N' S ∧
    boundedRows V A X N ∧ boundedRows V Q X N ∧ namesRows V A f X N τ ∧ Rise.Restricted V L X B ∧
    V.Rel A Y N' (oneSignal V A U R L a f τ X Y (V.app f a) B V.omega V.empty) ∧
    necessary V P L p (agrees V Q N K) ∧ necessary V P L p (agrees V R N' K)

theorem clean_tables [Countable V.obj] (c : Collapse V H A U f forms)
    (r : cutRecords V P L A U f f V.omega V.empty V.empty V.omegaTwo p K) :
    ∃ S, Count V S ∧ cleanTables V P L A U f p K S := by
  let R : GroundRelation V := fun e a t =>
    alignedCert V (e 0) (e 1) (e 2) (e 3) (e 4) (e 4) (e 5) (e 6) a (e 7) (e 8) t
  have d : InternallyCodedRelation V R := fun i a t =>
    dAlignedCert V (i 0) (i 1) (i 2) (i 3) (i 4) (i 4) (i 5) (i 6) a (i 7) (i 8) t
  let e := push P (push L (push A (push U (push f (push V.omega
    (push V.empty (push p (V.env K))))))))
  obtain ⟨_,b,y⟩ := count_collect d e c.hull.count
  obtain ⟨_,b₁,u⟩ := count_parts b
  obtain ⟨_,b₂,v⟩ := count_parts b₁
  obtain ⟨_,b₃,l⟩ := count_union b₁ b₂
  refine ⟨_,b₃,?_⟩
  intro a m n
  obtain ⟨_,s,_,_,_,_,_,_,_,N,τ,_,N',_,rfl,rfl,j,rfl,rfl,x,z,w,t,k,scope,h,o,q⟩ := y _ m (by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a⟩ := r a n m (V.laws.empty_spec _)
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,rfl,a⟩)
  obtain ⟨y₁,y₂⟩ := u _ _ s
  obtain ⟨v₁,v₂⟩ := v _ _ y₂
  change V.atPair f a _ at j
  obtain rfl := map_at c.maps.1 j
  exact ⟨_,_,_,_,_,_,_,_,x,z,w,t,(l _).mpr (.inl y₁),(l _).mpr (.inr v₁),(l _).mpr (.inr v₂),
    k,scope,(rowData_iff c.maps.1).mp h,o,q⟩

theorem clean_packet [Countable V.obj] (c : Collapse V H A U f forms)
    (r : cutRecords V P L A U f f V.omega V.empty V.empty V.omegaTwo p K) :
    ∃ B S Y, Count V B ∧ V.sub S B ∧ V.sub Y B ∧ cleanTables V P L A U f p K S ∧
      oldSlots V P L A U f Y := by
  obtain ⟨_,m⟩ := V.cartesian A A
  obtain ⟨S,a,t⟩ := clean_tables c r
  obtain ⟨Y,b,y⟩ := count_slots c.hull.count m P L f U
  obtain ⟨_,z,q⟩ := count_union a b
  exact ⟨_,S,Y,z,fun _ i => (q _).mpr (.inl i),fun _ i => (q _).mpr (.inr i),t,y⟩

end IU13B2.Dyadic.InternalTree.Loom
