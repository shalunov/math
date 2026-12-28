import ExactClosed

/-! Both the map computing the spectrum and a right inverse are sets of M.
The typed inverse by increasing ladders remains available separately. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 3000000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}} {C : Set (Set.Iic δ)}

variable {J₀ I A R H : ZFSet.{u}}

def Computes (D S C : ZFSet.{u}) := ∀ p ∈ through D, p ∈ C ↔ Approaches S p

theorem computes (S : Input M (ord δ)) (h : X ⊆ through (ord δ)) :
    Computes (ord δ) S.val X ↔ closedSet (accumulation (decode S)) = X := by
  have read (i : Set.Iic δ) :
      Approaches S.val (ord i.val) ↔ i ∈ accumulation (decode S) := by
    exact (congrArg (fun z => Approaches z (ord i.val)) (exact_sites S).symm).to_iff.trans
      (approaches_iff _ _)
  constructor
  · intro m
    ext p
    by_cases hp : p ∈ through (ord δ)
    · obtain ⟨i,rfl⟩ := through_iff.mp hp
      rw [m _ hp,read,set_decode]
    · exact iff_of_false (fun k => hp (closed_inside _ k)) (fun k => hp (h k))
  · rintro rfl p hp
    obtain ⟨i,rfl⟩ := through_iff.mp hp
    exact (set_decode _ _).trans (read i).symm

structure GroundMaps (M D I A R H : ZFSet.{u}) : Prop where
  choices : Relative.Pow M D I
  codomain : A ∈ M
  closed : ∀ c, c ∈ A ↔ c ∈ M ∧ ClosedCode M D c
  map_mem : R ∈ M
  surjection : Onto I A R
  spec : ∀ s ∈ I, ∀ c ∈ A, pair s c ∈ R ↔ Computes D s c
  section_mem : H ∈ M
  section_fn : IsFunc A I H
  right : ∀ c s, pair c s ∈ H → pair s c ∈ R

theorem GroundMaps.read (m : GroundMaps M (ord δ) I A R H)
    (S : Input M (ord δ)) (c : ZFSet.{u}) :
    pair S.val c ∈ R ↔ closedSet (accumulation (decode S)) = c := by
  have si := (m.choices.2 _).mpr S.property
  obtain ⟨z,hz,uniq⟩ := m.surjection.1.2 _ si
  have za := (pair_mem_prod.mp (m.surjection.1.1 hz)).2
  have e := (computes S ((m.closed _).mp za).2.1).mp ((m.spec _ si z za).mp hz)
  exact ⟨fun h => e.trans (uniq _ h).symm,fun h => (e.symm.trans h) ▸ hz⟩

theorem ground_maps (hyp : Hyp M (ord δ) L) (d : Data M (ord δ) L V T E J₀ X Y)
    (pow : Relative.Pow M (ord δ) I) : ∃ A R H, GroundMaps M (ord δ) I A R H := by
  have W := d.space
  obtain ⟨A,am,closed⟩ := closed_collection W d.dom (code_mem W d.dom (width hyp d.scale))
  let R := pairSep (Computes (ord δ)) I A
  have v := two (through_mem W d.dom) am
  have rm : R ∈ M := relation W pow.1 am v _
    (Test.every W (parameter v 0).up.up
      ((Test.mem Slot.new Slot.new.up).iff (approachTest W Slot.new.up.up Slot.new)))
  have rel (S : Input M (ord δ)) (c : ZFSet.{u}) :
      pair S.val c ∈ R ↔ closedSet (accumulation (decode S)) = c := by
    constructor
    · intro k
      obtain ⟨_,ca,m⟩ := rel_pair.mp k
      exact (computes S ((closed _).mp ca).2.1).mp m
    · intro e
      have ca := (closed c).mpr ((raw_ground hyp d c).mp ⟨S,e⟩)
      exact rel_pair.mpr ⟨(pow.2 _).mpr S.property,ca,(computes S ((closed _).mp ca).2.1).mpr e⟩
  have onto : Onto I A R := by
    refine ⟨⟨rel_sub,?_⟩,?_⟩
    · intro s si
      let S : Input M (ord δ) := ⟨s,(pow.2 _).mp si⟩
      exact ⟨_,(rel S _).mpr rfl,fun _ k => ((rel S _).mp k).symm⟩
    · intro c ca
      obtain ⟨S,e⟩ := (raw_ground hyp d c).mpr ((closed c).mp ca)
      exact ⟨_,(pow.2 _).mpr S.property,(rel S _).mpr e⟩
  obtain ⟨K,km,flipK⟩ := flip W am pow.1 rm
  have idx := Indexed.power W hyp (domain_index W hyp d.scale) pow
  obtain ⟨G,gm,single,correct,total⟩ := choose_relation W am idx km
  refine ⟨A,R,G ∩ prod A I,pow,am,closed,rm,onto,?_,inter_mem W gm (W.prod am pow.1),
    ⟨fun _ e => (mem_inter.mp e).2,?_⟩,?_⟩
  · intro s si c ca
    exact rel_pair.trans (and_iff_right si |>.trans (and_iff_right ca))
  · intro c ca
    obtain ⟨s,si,sc⟩ := onto.2 _ ca
    obtain ⟨t,ti,ct⟩ := total _ ca _ si ((flipK _ _).mpr ⟨ca,si,sc⟩)
    exact ⟨t,mem_inter.mpr ⟨ct,pair_mem_prod.mpr ⟨ca,ti⟩⟩,fun _ e => single _ _ _ (mem_inter.mp e).1 ct⟩
  · exact fun c s e => ((flipK _ _).mp (correct _ _ (mem_inter.mp e).1)).2.2

end ClosedSites.Shared
end
