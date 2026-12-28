import LoomRecord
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

theorem commands (d : Grid V π) (a : Valid V p) (k s H : V.obj) :
    ∃ r, V.mem r (C V) ∧ Commands V V.omega (C V) V.empty V.one π k p s H r := by
  obtain ⟨l,v⟩ := indices a
  let h := push π (push V.omega (push (C V) (push V.empty (push V.one
    (push k (push p (push s (push H (V.env l)))))))))
  obtain ⟨r,w⟩ := V.cut V.omega h (fun b =>
    ∃ f i j n, Position V (b 1) f i j n (b 0) ∧
      Instruction V (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) f i j n)
    (by unfold Position Address
        repeat first | apply instruction_def | apply D.orderedEq | apply D.atPair | apply D.some | apply D.both)
  change ∀ m, V.mem m r ↔ V.mem m V.omega ∧ ∃ f i j n, Position V π f i j n m ∧
    Instruction V V.omega (C V) V.empty V.one k p s H l f i j n at w
  refine ⟨r,(V.laws.power_spec _ _).mpr (fun _ b => ((w _).mp b).1),l,v,?_⟩
  intro f i j n b c e g
  constructor
  · rintro ⟨_,y,x⟩
    obtain ⟨_,_,_,_,_,z,t⟩ := (w _).mp y
    obtain ⟨rfl,rfl,rfl,rfl⟩ := position_unique d x z
    exact t
  intro t
  obtain ⟨m,y,x⟩ := position_total d b c e g
  exact ⟨m,(w _).mpr ⟨y,f,i,j,n,x,t⟩,x⟩

def Execute (V : ZFCModel.{0}) (o z u π r t : V.obj) :=
  (∀ n, V.mem n o → MarkedBit V π r z z z n → V.mem n t) ∧
    ∀ i, V.mem i o → ∃ j, V.mem j o ∧ ¬∃ n, V.mem n t ∧ MarkedBit V π r u i j n

theorem execute (d : Commands V V.omega (C V) V.empty V.one π k p s H r)
    (e : V.mem t (C V)) :
    Execute V V.omega V.empty V.one π r t ↔ Probe V V.omega (C V) k p s H t := by
  obtain ⟨l,b,v⟩ := d
  have z := V.laws.infinity.1.1
  have a : V.mem V.one V.omega := V.laws.infinity.1.2 _ z
  have r₀ : V.one ≠ V.empty := V.succ_ne _
  refine and_congr (forall_congr' fun n => imp_congr_right fun m =>
    imp_congr ((v _ _ _ _ z z z m).trans ?_) Iff.rfl) ?_
  · exact ⟨fun h => h.elim And.right (fun q => (r₀ q.1.symm).elim),fun h => .inl ⟨rfl,h⟩⟩
  constructor
  · intro q x y h
    obtain ⟨i,u,w⟩ := b.1 _ _ h
    obtain ⟨j,m,k⟩ := q i u
    exact ⟨_,m,fun ⟨n,t₀,l⟩ => k ⟨n,t₀,(v _ _ _ _ a u m
      ((V.laws.power_spec _ _).mp e _ t₀)).mpr (.inr ⟨rfl,x,y,h,w,l⟩)⟩⟩
  intro q i u
  by_cases l₀ : ∃ x y, V.atPair p x y ∧ V.atPair l x i
  · obtain ⟨x,y,h,w⟩ := l₀
    obtain ⟨j,m,c⟩ := q x y h
    refine ⟨j,m,?_⟩
    rintro ⟨n,t₀,g⟩
    rcases (v _ _ _ _ a u m ((V.laws.power_spec _ _).mp e _ t₀)).mp g with l|⟨_,x',y',h',w',l⟩
    · exact r₀ l.1
    obtain ⟨rfl,rfl⟩ := b.2 _ _ _ _ _ h h' w w'
    exact c ⟨n,t₀,l⟩
  refine ⟨_,z,?_⟩
  rintro ⟨n,t₀,g⟩
  rcases (v _ _ _ _ a u z ((V.laws.power_spec _ _).mp e _ t₀)).mp g with l|⟨_,x,y,h,w,_⟩
  · exact r₀ l.1
  exact l₀ ⟨_,_,h,w⟩

end IU13B2.Dyadic.InternalTree.Loom
