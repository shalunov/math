import ExactLadder

/-! Apply the ground GCH selector to the ground power of the product.
The ladder bundle and its union are both obtained by Separation in M. -/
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


theorem sub_code (h : α ≤ β) : ord α ⊆ ord β := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := element hx
  exact order_code.mpr (ha.trans_le h)

theorem domain_index (W : Space M) (hyp : Hyp M (ord δ) L)
    (s : Scale M (ord δ) L V) : Indexed M (ord δ) := by
  obtain ⟨i,hi⟩ := index_nonempty hyp s
  obtain ⟨t,it,_⟩ := s.1.1.2 _ hi
  have tl := (pair_mem_prod.mp (s.1.1.1 it)).2
  have o := hyp.singular.1.1.1
  have dl := o.1 _ tl _ (s.1.2.1 _ hi _ tl it).1
  exact ⟨hyp.index,L,hyp.bound,hyp.singular.1,identity_below W hyp.index (o.1 _ dl)⟩

def ImageOn (F y : ZFSet.{u}) := ∃ n ∈ Ω, pair n y ∈ F

theorem isolated_row (p : Set.Iic δ) (h : CodedLadder (closedSet C) (ord p.val) f) :
    ¬ AccPt p (Filter.principal C) := by
  obtain ⟨y,iy,_⟩ := h.1.1.2 _ (nat_in 0)
  have yp := (pair_mem_prod.mp (h.1.1.1 iy)).2
  obtain ⟨b,hb,rfl⟩ := element yp
  intro acc
  obtain ⟨_,⟨j,hj,rfl⟩,lo,hi⟩ := (reaches_iff.mp (subspace.mp acc)).2 b hb
  exact lo.not_ge (order_code.mp ((h.2 _ (nat_in 0) _ yp iy).2 _
    ((set_decode _ _).mpr hj) (order_code.mpr hi))).le

theorem decode_ladder (p : Tip C) (h : CodedLadder (closedSet C) (ord p.val.val) f) :
    ∃ l : Ladder C p.val, ∀ y, y ∈ strand l ↔ ImageOn f y := by
  obtain ⟨φ,hφ⟩ := read_omega h.1.1
  have inc : StrictMono φ := by
    intro i j lt
    have ij : (i : Ordinal.{u}) < j := by exact_mod_cast lt
    exact order_code.mp ((h.2 _ (nat_in j) _ (order_code.mpr (hφ j).1) (hφ j).2).1
      _ (order_code.mpr ij) _ (order_code.mpr (hφ i).1) (hφ i).2)
  have past : ∀ z ∈ C, z < p.val → ∀ n, z.val < φ n := by
    intro z hz lt n
    exact order_code.mp ((h.2 _ (nat_in n) _ (order_code.mpr (hφ n).1) (hφ n).2).2
      _ ((set_decode _ _).mpr hz) (order_code.mpr lt))
  have tend (x) (hx : x < p.val.val) : ∃ n, x < φ n := by
    obtain ⟨i,hi,y,_,iy,k⟩ := h.1.2 _ (order_code.mpr hx)
    obtain ⟨n,rfl⟩ := (natural _).mp hi
    obtain rfl := (h.1.1.2 _ hi).unique iy (hφ n).2
    exact ⟨n+1,(k.elim (fun e => (ord_unique e).le) (fun e => (order_code.mp e).le)).trans_lt
      (inc (Nat.lt_succ_self _))⟩
  refine ⟨⟨φ,inc,fun n => (hφ n).1,past,tend⟩,fun y => ?_⟩
  rw [strand,ZFSet.mem_range]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨_,nat_in n,(hφ n).2⟩
  · rintro ⟨i,hi,iy⟩
    obtain ⟨n,rfl⟩ := (natural _).mp hi
    exact ⟨n,(h.1.1.2 _ hi).unique (hφ n).2 iy⟩

theorem bundle_in_ground (W : Space M) (hd : ord δ ∈ M) (hw : Ω ∈ M)
    (hc : GroundClosed M C) (hX : X ∈ M) (hR : r ∈ M) (F : System C)
    (graph : ∀ p : Tip C, ∃ f ∈ X, pair (ord p.val.val) f ∈ r ∧
      ∀ y, y ∈ strand (F p) ↔ ImageOn f y)
    (only : ∀ p ∈ closedSet C, ∀ f ∈ X, pair p f ∈ r → CodedLadder (closedSet C) p f)
    (single : Single r) : bundle F ∈ M := by
  obtain ⟨Y,ym,pow⟩ := W.power hd
  have sm (p : Tip C) : strand (F p) ⊆ ord δ := by
    intro y hy
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hy
    exact order_code.mpr (((F p).lt n).trans_le p.val.property)
  have inY (p : Tip C) : strand (F p) ∈ Y := by
    obtain ⟨f,fx,_,e⟩ := graph p
    have v := two hw (W.down hX fx)
    obtain ⟨Z,zm,k⟩ := select W hd v
      (Test.someIn W (parameter v 0) (Test.edge W Slot.new input.up (parameter v 1).up))
    have eq : strand (F p) = Z := by
      ext y
      rw [k]
      exact ⟨fun h => ⟨sm p h,(e _).mp h⟩,fun h => (e _).mpr h.2⟩
    exact (pow _).mpr ⟨eq.symm ▸ zm,sm p⟩
  have v := (((two hc.1 hX).cons hR).cons hd).cons hw
  obtain ⟨Z,zm,k⟩ := select W ym v
    (Test.someIn W (parameter v 3) (Test.someIn W (parameter v 4).up
      ((Test.edge W Slot.new.up Slot.new (parameter v 2).up.up).and
        (Test.every W (parameter v 1).up.up
          ((Test.mem Slot.new input.up.up.up).iff
            (Test.someIn W (parameter v 0).up.up.up
              (Test.edge W Slot.new Slot.new.up Slot.new.up.up)))))))
  have eq : bundle F = Z := by
    ext z
    rw [k,bundle,ZFSet.mem_range]
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨f,fx,edge,e⟩ := graph p
      exact ⟨inY p,_,(set_decode _ _).mpr p.property.1,f,fx,edge,fun y _ => e y⟩
    · rintro ⟨zy,x,xc,f,fx,edge,e⟩
      obtain ⟨b,rfl⟩ := ZFSet.mem_range.mp xc
      let p : Tip C := ⟨b.val,b.property,isolated_row b.val (only _ xc f fx edge)⟩
      obtain ⟨g,_,eg,hg⟩ := graph p
      obtain rfl := single _ _ _ edge eg
      refine ⟨p,?_⟩
      change strand (F p) = z
      ext y
      exact ⟨fun h => (e _ (sm p h)).mpr ((hg _).mp h),
        fun h => (hg _).mpr ((e _ (((pow _).mp zy).2 h)).mp h)⟩
  exact eq.symm ▸ zm

def CodedSystem {C : Set (Set.Iic δ)} (M : ZFSet.{u}) (F : System C) :=
  bundle F ∈ M ∧ ∀ p : Tip C, ∃ f ∈ M,
    CodedLadder (closedSet C) (ord p.val.val) f ∧
    ∀ y, y ∈ strand (F p) ↔ ImageOn f y

theorem collect_ladders (W : Space M) (hyp : Hyp M (ord δ) L)
    (scale : Scale M (ord δ) L V) (hc : GroundClosed M C) :
    ∃ F : System C, CodedSystem M F := by
  have hd := hyp.index
  have le := width hyp scale
  have hw := code_mem W hd le
  have id := domain_index W hyp scale
  have iw := Indexed.sub W id hw (sub_code le)
  obtain ⟨X,pow⟩ := W.power (W.prod hw hd)
  have ix := Indexed.power W hyp (Indexed.product W hyp iw id) pow
  let R := pairSep (CodedLadder (closedSet C)) (closedSet C) X
  have v := two hc.1 hw
  have rm : R ∈ M := relation W hc.1 pow.1 v _
    (codedLadderTest W (parameter v 0).up.up Slot.new.up Slot.new (parameter v 1).up.up)
  obtain ⟨r,hr,single,good,total⟩ := choose_relation W hc.1 ix rm
  have only (p) (_ : p ∈ closedSet C) (f) (_ : f ∈ X) (e : pair p f ∈ r) :
      CodedLadder (closedSet C) p f := (rel_pair.mp (good _ _ e)).2.2
  have row (p : Tip C) : ∃ l : Ladder C p.val, ∃ f ∈ X,
      pair (ord p.val.val) f ∈ r ∧ ∀ y, y ∈ strand l ↔ ImageOn f y := by
    have pc := (set_decode C p.val).mpr p.property.1
    have sub := sub_code (show p.val.val ≤ δ from p.val.property)
    obtain ⟨g,gm,cg⟩ := make_ladder W hw hc p (Indexed.sub W id (W.down hc.1 pc) sub)
    have gx : g ∈ X := by
      refine (pow.2 _).mpr ⟨gm,?_⟩
      intro z hz
      obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (cg.1.1.1 hz)
      exact pair_mem_prod.mpr ⟨hi,sub hy⟩
    obtain ⟨f,fx,e⟩ := total _ pc _ gx (rel_pair.mpr ⟨pc,gx,cg⟩)
    obtain ⟨l,h⟩ := decode_ladder p (only _ pc _ fx e)
    exact ⟨l,f,fx,e,h⟩
  choose F h using row
  refine ⟨F,bundle_in_ground W hd hw hc pow.1 hr F h only single,?_⟩
  intro p
  obtain ⟨f,fx,pf,ranges⟩ := h p
  exact ⟨f,W.down pow.1 fx,only _ ((set_decode C p.val).mpr p.property.1) _ fx pf,ranges⟩

theorem ground_equivalence (W : Space M) (hyp : Hyp M (ord δ) L)
    (scale : Scale M (ord δ) L V) (C : Set (Set.Iic δ)) :
    (∃ S : allowed M δ, accumulation S.val = C) ↔ GroundClosed M C := by
  constructor
  · rintro ⟨S,rfl⟩
    exact forward_ground W hyp.index S
  · intro h
    obtain ⟨F,m⟩ := collect_ladders W hyp scale h
    exact ⟨⟨_,inverse_mem W hyp.index m.1⟩,
      reconstruct (admissible W (code_mem W hyp.index (width hyp scale)) h) F⟩

end ClosedSites.Shared
end
