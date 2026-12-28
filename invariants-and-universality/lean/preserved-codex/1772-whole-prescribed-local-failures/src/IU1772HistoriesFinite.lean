import IU1772HistoriesBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def SplitBit (a i k l j : ZFSet.{u}) :=
  (i ∈ a ∧ j = k) ∨ (i ∉ a ∧ j = l)

theorem split_bit (W : Space N) (rm : r ∈ N) (ir : Infinite N r)
    (sq : Below N (prod r r) r) (im : i ∈ N) (py : Pow N i Y)
    (p : Pow N (insert i i) X) (a : Below N Y r)
    (kr : k ∈ r) (lr : l ∈ r) (ne : k ≠ l) : Below N X r := by
  obtain ⟨f,fm,g⟩ := a
  let A := pairSep (fun x y => Field y fun z j =>
    SplitBit x i k l j ∧ ∃ v ∈ Y, pair v z ∈ f ∧
      ∀ s ∈ i, s ∈ v ↔ s ∈ x) X (prod r r)
  have u := (((two fm py.1).cons (W.down rm lr)).cons (W.down rm kr)).cons im
  have m := W.prod rm rm
  have am : A ∈ N := by
    refine relation W p.1 m u _ ?_
    exact fieldTest (fun _ h _ l => W.down h l) Slot.new
      (fun (q : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) z j =>
        SplitBit q.2.1 i k l j ∧ ∃ v ∈ Y, pair v z ∈ f ∧ ∀ s ∈ i, s ∈ v ↔ s ∈ q.2.1)
      ((((Test.mem (parameter u 0).up.up.up.up Slot.new.up.up.up).and
          (Test.eq Slot.new (parameter u 1).up.up.up.up)).or
         ((Test.mem (parameter u 0).up.up.up.up Slot.new.up.up.up).not.and
          (Test.eq Slot.new (parameter u 2).up.up.up.up))).and
       (Test.someIn W (parameter u 4).up.up.up.up
         ((Test.edge W Slot.new Slot.new.up.up (parameter u 3).up.up.up.up.up).and
          (Test.every W (parameter u 0).up.up.up.up.up
            ((Test.mem Slot.new Slot.new.up).iff (Test.mem Slot.new Slot.new.up.up.up.up.up))))))
  refine compose_injections W p.1 m rm
    (thin_relation W p.1 (indexed_below W (self_index W rm ir) m sq) am ?_ ?_) sq
  · intro x h
    have v : x ∩ i ∈ Y :=
      (py.2 _).mpr ⟨inter_mem W ((p.2 _).mp h).1 im,fun _ l => (mem_inter.mp l).2⟩
    obtain ⟨z,e,_⟩ := g.1.2 _ v
    have zr := (pair_mem_prod.mp (g.1.1 e)).2
    have bit : ∃ j ∈ r, SplitBit x i k l j := by
      by_cases b : i ∈ x
      · exact ⟨k,kr,.inl ⟨b,rfl⟩⟩
      exact ⟨l,lr,.inr ⟨b,rfl⟩⟩
    obtain ⟨j,jr,b⟩ := bit
    have h' := pair_mem_prod.mpr ⟨zr,jr⟩
    exact ⟨_,h',rel_pair.mpr ⟨h,h',field_pair.mpr
      ⟨b,_,v,e,fun _ y => mem_inter.trans (and_iff_left y)⟩⟩⟩
  intro x y z a b
  obtain ⟨hx,_,v,j,rfl,q,c,_,e,h⟩ := rel_pair.mp a
  obtain ⟨hy,_,w⟩ := rel_pair.mp b
  obtain ⟨q',d,_,e',h'⟩ := field_pair.mp w
  obtain rfl := g.2 _ _ _ e e'
  have test : i ∈ x ↔ i ∈ y := by
    rcases q with ⟨hbit,rfl⟩|⟨hbit,rfl⟩ <;> rcases q' with ⟨hsecond,v⟩|⟨hsecond,v⟩
    · exact iff_of_true hbit hsecond
    · exact (ne v).elim
    · exact (ne v.symm).elim
    exact iff_of_false hbit hsecond
  have at' (s) (u : s ∈ insert i i) : s ∈ x ↔ s ∈ y := by
    rcases mem_insert_iff.mp u with rfl|u
    · exact test
    exact (h s u).symm.trans (h' s u)
  exact ZFSet.ext fun s =>
    ⟨fun l => (at' s (((p.2 _).mp hx).2 l)).mp l,fun l => (at' s (((p.2 _).mp hy).2 l)).mpr l⟩

theorem finite_width (W : Space N) (rm : r ∈ N) (ir : Infinite N r)
    (sq : Below N (prod r r) r) (o : Digits O)
    (t : Nat) (p : Pow N (num t) X) : Below N X r := by
  have k := digits_sub o ir
  induction t generalizing X with
  | zero =>
    refine thin_relation W p.1 (self_index W rm ir) (W.prod p.1 rm)
      (fun x h => ⟨_,k (o.mem 0),pair_mem_prod.mpr ⟨h,k (o.mem 0)⟩⟩) ?_
    intro x y z h l
    have e (x) (m : x ∈ X) : x = ∅ := (eq_empty _).mpr fun _ b =>
      notMem_empty _ (((p.2 _).mp m).2 b)
    exact (e _ (pair_mem_prod.mp h).1).trans (e _ (pair_mem_prod.mp l).1).symm
  | succ t ih =>
    have tm := W.down rm (k (o.mem t))
    obtain ⟨Y,py⟩ := W.power tm
    exact split_bit W rm ir sq tm py p (ih py) (k (o.mem 0)) (k (o.mem 1))
      (fun m => Nat.zero_ne_one (digit_inj m))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
end
