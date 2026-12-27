import IU611Outputs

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

theorem World.pairs (k : World M c r a u s g b t) : Pairs M c b := by
  intro p hp
  obtain ⟨_,_,x,y,e⟩ := (k.prod _).mp hp
  exact ⟨_,_,k.inside _ x,k.inside _ y,e⟩

theorem World.pairLive (k : World M c r a u s g b t) : Live M c t := by
  intro p hp
  obtain ⟨_,l,_⟩ := z.foundation _ ((k.pair _).mp hp).2.1
  obtain ⟨_,_,x,y,rfl⟩ := k.pairs _ (((k.pair _).mp hp).1 _ l)
  exact ⟨_,_,x,y,l⟩

theorem World.gridLive (k : World M c r a u s g b t) : Live M c g := by
  intro w hw
  obtain ⟨_,_,a,b,⟨_,_,l,m,_⟩,v⟩ := (k.grid _).mp hw
  exact ⟨_,_,within k.inside k.single a _ l,within k.inside k.single b _ m,
    (productPair v).mpr ⟨l,m⟩⟩

variable {o : Bool}
variable (seq : Sequence J R A U h d e)
    (full : ∀ i, N.mem i N.omega → FullAt J i)
variable (world : World N C R A U S G B' T)
include seq full world

theorem branchMap (hc : Cantor M c) (dh : AllDense N T H) (se : Schedule M (J.up H) e)
    (inside : M.sub (J.up A) c) :
    ∃ f, M.Map f c c ∧ ∀ x, M.mem x c → Output M h x (M.app f x) := by
  apply makeGraph (outputDef h)
  · intro x _
    have w : Tail M x x M.empty := fun _ _ _ => Iff.rfl
    have m := tailMeets seq full world dh se z.infinity.1.1 w
    obtain ⟨_,_,hx,_,read⟩ := filterRecords J hc world.cantor world.pairLive m
      (traceFollow ..) (fun _ => pairDecides world.cantor world.pair world.pairs)
    exact ⟨_,hx,(recorded seq full (fun _ => w) read).1⟩
  exact fun _ _ _ _ u v => outputUnique seq full hc inside u v

omit world in
theorem readBranch (hc : Cantor M c) (inside : M.sub (J.up A) c)
    (ha : M.mem a c) (hb : M.mem b c) (xa : Output M h x a) (yb : Output M h y b)
    (co : o = true → Tail M x y m) (hcN : Cantor N C) (live : Live N C G)
    (dec : ∀ i, N.mem i N.omega → ∃ d, Dense N G d ∧ ∀ p, N.mem p d → Decides N p i)
    (meets : Meets N G (Follow J o h x y m)) : Records J G (Follow J o h x y m) a b := by
  obtain ⟨u,v,hu,hv,rd⟩ := filterRecords J hc hcN live meets (traceFollow ..) dec
  obtain ⟨t,w⟩ := recorded seq full co rd
  rw [outputUnique seq full hc inside ha hu xa t,outputUnique seq full hc inside hb hv yb w]
  exact rd

end IU611.Fusion
