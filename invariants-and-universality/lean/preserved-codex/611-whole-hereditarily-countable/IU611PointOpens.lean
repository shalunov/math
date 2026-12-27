import IU611PointTests

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500
open IU16410
noncomputable section
namespace IU611.Fusion
universe u
open IU611.L IU611.Martin IU611.Hjorth
variable {M N : Sets.{u}} [z : ZF M] [zn : ZF N]
variable {α : Type u} {E : Context M α}
variable {a b c d e f g h i j k l m n p q r s t v w x y u B : M.obj}
variable {J : Inclusion N M} {A B' C D F G H I K L' P Q R S T U V W X Y : N.obj}

def Cylinder (M : Sets.{u}) (l z : M.obj) :=
  ∀ x y w, z = M.ordered x y → Zip M x y w → M.sub l w

theorem cylinderCut (hp : OD M u u p) (lab : Word M M.omega l) :
    ∃ b, OD M u u b ∧ ∀ z, M.mem z b ↔ M.mem z p ∧ Cylinder M l z := by
  obtain ⟨b,k⟩ := separate p (P:=Cylinder M l)
    (by unfold Cylinder;repeat' first | apply L.D.zip | foStep)
  refine ⟨b,?_,k⟩
  apply odFromTwo hp (expressOD u u (wordExpress (omegaOrdinal M) lab))
    (P:=fun p l b => ∀ z, M.mem z b ↔ M.mem z p ∧ Cylinder M l z)
  · intro α E P L B hp hl hb;unfold Cylinder;repeat' first | apply Pure.zip | pureStep
  exact fun x => ⟨fun h => z.ext _ _ (fun i => (h i).trans (k i).symm),fun e => e.symm ▸ k⟩

theorem pairBitCut (co : Conditions M u a g) (hp : M.mem p g)
    (e : M.atPair p x y) (hi : M.mem i M.omega) (hj : M.mem j M.omega) (hk : M.mem k M.omega)
    (xj : M.atPair x i j) (yk : M.atPair y i k) :
    ∃ b, M.mem b g ∧ M.sub b p ∧ M.atPair b x y ∧ Locks M b i j k := by
  let P := fun t => ∃ v w, t = M.ordered v w ∧ M.atPair v i j ∧ M.atPair w i k
  obtain ⟨b,h⟩ := separate p (P:=P) (by unfold P;repeat' foStep)
  have bxy := (h _).mpr ⟨e,_,_,rfl,xj,yk⟩
  have sub : M.sub b p := fun _ m => ((h _).mp m).1
  obtain ⟨pa,_,op⟩ := (co _).mp hp
  refine ⟨b,(co _).mpr ⟨fun _ m => pa _ (sub _ m),fun v => z.empty_spec _ (v ▸ bxy),?_⟩,
    sub,bxy,?_⟩
  · apply odFromThree op (ordinalOD u u (natOrdinal hi))
      (orderedOD (ordinalOD u u (natOrdinal hj)) (ordinalOD u u (natOrdinal hk)))
      (P:=fun p i a b => ∃ j k, a = M.ordered j k ∧ ∀ t, M.mem t b ↔
        M.mem t p ∧ ∃ v w, t = M.ordered v w ∧ M.atPair v i j ∧ M.atPair w i k)
    · intro α E P I A B hp hi ha hb;repeat' pureStep
    intro w
    refine ⟨?_,fun e => ⟨_,_,rfl,e.symm ▸ h⟩⟩
    rintro ⟨_,_,a,l⟩
    obtain ⟨rfl,rfl⟩ := orderedEq.mp a
    exact z.ext _ _ (fun i => (l i).trans (h i).symm)
  intro x y r
  obtain ⟨_,_,eq,d⟩ := ((h _).mp r).2
  obtain ⟨rfl,rfl⟩ := orderedEq.mp eq
  exact d

theorem pointLeaf (hc : Cantor M c) (pa : Pairs M c a) (co : Conditions M u a g)
    (hp : M.mem p g) (e : M.atPair p x y) (zip : Zip M x y w) (lab : Word M M.omega l) :
    M.sub l w ↔ ∃ q, M.mem q g ∧ M.sub q p ∧ M.atPair q x y ∧ Opposes M g q (ErrorAt M l) := by
  obtain ⟨sub,_,op⟩ := (co _).mp hp
  obtain ⟨hx,hy⟩ := (pa.sub sub).get e
  constructor
  · intro good
    obtain ⟨b,ob,h⟩ := cylinderCut op lab
    have bxy : M.atPair b x y := by
      refine (h _).mpr ⟨e,?_⟩
      intro x' y' w' eq zip'
      obtain ⟨rfl,rfl⟩ := orderedEq.mp eq
      rwa [←zipUnique ((hc _).mp hx) ((hc _).mp hy) zip zip']
    have bp : M.sub b p := fun _ m => ((h _).mp m).1
    refine ⟨b,(co _).mpr ⟨fun _ m => sub _ (bp _ m),fun v => z.empty_spec _ (v ▸ bxy),ob⟩,
      bp,bxy,?_⟩
    rintro q hq qb r _ qr ⟨i,j,k,_,v,_,_,locks,ne⟩
    obtain ⟨t,m,_⟩ := z.foundation _ ((co _).mp hq).2.1
    obtain ⟨x',y',x'c,y'c,rfl⟩ := pa _ (((co _).mp hq).1 _ m)
    obtain ⟨_,u⟩ := zipExists ((hc _).mp x'c) ((hc _).mp y'c)
    have t := ((h _).mp (qb _ m)).2 _ _ _ rfl u
    obtain ⟨j,k⟩ := locks _ _ (qr _ m)
    exact ne (u.2 _ _ _ _ j k (t _ v))
  rintro ⟨q,hq,_,t,v⟩ b hb
  obtain ⟨n,hn,m⟩ := lab
  obtain ⟨i,hi,rfl⟩ := m.1 _ hb
  have h := omegaTrans M _ hn _ hi
  have g1 := (((hc _).mp hx).2 _ h)
  have g2 := (((hc _).mp hy).2 _ h)
  obtain ⟨_,hr,s,_,lock⟩ := pairBitCut co hq t h (twoSub M _ g1.1) (twoSub M _ g2.1) g1.2 g2.2
  have d : Digit M (M.app x i) (M.app y i) (M.app l i) :=
    Classical.byContradiction fun ne => v _ hr s _ hr (fun _ e => e)
      ⟨_,_,_,_,(m.2 _ hi).2,g1.1,g2.1,lock,ne⟩
  have ew := (zip.1.2 _ h).2
  rw [d.unique (zip.2 _ _ _ _ g1.2 g2.2 ew)]
  exact ew

end IU611.Fusion
