import ScaleExistence

/-! One graph of increasing sequences in M, indexed by all pairs of a closed set and one of its isolated points. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
noncomputable section
universe u
namespace ClosedSites.Shared
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative ClosedSites.Model
open scoped Classical
variable {M D L V S T E J a b i j k r x y z f g X Y n t I U F R : ZFSet.{u}} {δ : Ordinal.{u}}
open MixedBV.Ground.Relative.Native MixedBV.Ground.Relative.Native.Signed
open MixedBV.Ground.Relative.Native.Signed.Fusion
open Ordinal Order
local notation "Ω" => ord ω
variable {α β : Ordinal.{u}}


variable {A K B c p : ZFSet.{u}} {C : Set (Set.Iic δ)}

structure LadderGraph (M D A B K : ZFSet.{u}) : Prop where
  pool : Relative.Pow M (prod Ω D) B
  mem : K ∈ M
  single : Single K
  exactAt : ∀ c p f, pair (pair c p) f ∈ K →
    c ∈ A ∧ p ∈ c ∧ f ∈ B ∧ CodedLadder c p f
  covers : ∀ c ∈ A, ∀ p ∈ c, ¬ Approaches c p → ∃ f, pair (pair c p) f ∈ K

theorem joint_ladders (W : Space M) (H : Hyp M (ord δ) L) (scale : Scale M (ord δ) L V)
    (am : A ∈ M) (closed : ∀ c ∈ A, c ∈ M ∧ ClosedCode M (ord δ) c) :
    ∃ B K, LadderGraph M (ord δ) A B K := by
  have im := through_mem W H.index
  have wd := width H scale
  have hw := code_mem W H.index wd
  have id := domain_index W H scale
  have iw := Indexed.sub W id hw (sub_code wd)
  obtain ⟨B,pow⟩ := W.power (W.prod hw H.index)
  have ix := Indexed.power W H (Indexed.product W H iw id) pow
  let R := pairSep (fun z f => split M z fun c p => p ∈ c ∧ CodedLadder c p f)
    (prod A (through (ord δ))) B
  have v := two hw am
  have rm : R ∈ M := relation W (W.prod am im) pow.1 v _
    (splitTest W Slot.new.up
      (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) c p => p ∈ c ∧ CodedLadder c p w.1)
      ((Test.mem Slot.new Slot.new.up).and
        (codedLadderTest W Slot.new.up Slot.new Slot.new.up.up (parameter v 0).up.up.up.up)))
  obtain ⟨K,km,single,good,total⟩ := choose_relation W (W.prod am im) ix rm
  refine ⟨B,K,pow,km,single,?_,?_⟩
  · intro c p f k
    obtain ⟨cp,fb,m⟩ := rel_pair.mp (good _ _ k)
    obtain ⟨_,_,pc,lad⟩ := split_iff.mp m
    exact ⟨(pair_mem_prod.mp cp).1,pc,fb,lad⟩
  intro c ca p pc iso
  have h := closed _ ca
  have eq := encode_points h.2.1
  have hc : GroundClosed M (Points δ c) := ground_code.mpr (eq.symm ▸ h)
  obtain ⟨q,rfl⟩ := through_iff.mp (h.2.1 pc)
  have tip : ¬ AccPt q (Filter.principal (Points δ c)) := by
    rw [← meets_iff,eq]
    exact iso
  let pt : Tip (Points δ c) := ⟨q,pc,tip⟩
  have sub := sub_code (show q.val ≤ δ from q.property)
  obtain ⟨f,fm,lad⟩ := make_ladder W hw hc pt (Indexed.sub W id (W.down h.1 pc) sub)
  change CodedLadder _ (ord q.val) f at lad
  rw [eq] at lad
  have fb : f ∈ B := by
    refine (pow.2 _).mpr ⟨fm,?_⟩
    intro z hz
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod.mp (lad.1.1.1 hz)
    exact pair_mem_prod.mpr ⟨hi,sub hy⟩
  have d := pair_mem_prod.mpr ⟨ca,h.2.1 pc⟩
  obtain ⟨g,_,e⟩ := total _ d _ fb (rel_pair.mpr ⟨d,fb,split_iff.mpr ⟨h.1,W.down h.1 pc,pc,lad⟩⟩)
  exact ⟨g,e⟩

def ReadsRows (K : ZFSet.{u}) (F : System C) :=
  ∀ p : Tip C, ∃ f, pair (pair (closedSet C) (ord p.val.val)) f ∈ K ∧
    (∀ y, y ∈ strand (F p) ↔ ImageOn f y) ∧
    ∀ n : ℕ, pair (ord n) (ord ((F p).atN n)) ∈ f

theorem LadderGraph.system (t : LadderGraph M (ord δ) A B K)
    (W : Space M) (hd : ord δ ∈ M) (hw : Ω ∈ M) (hc : GroundClosed M C)
    (ca : closedSet C ∈ A) :
    ∃ F : System C, CodedSystem M F ∧ ReadsRows K F := by
  let r := pairSep (fun p f => pair (pair (closedSet C) p) f ∈ K) (closedSet C) B
  have v := two hc.1 t.mem
  have rm : r ∈ M := relation W hc.1 t.pool.1 v _
    (doubleEdge W (parameter v 0).up.up Slot.new.up Slot.new (parameter v 1).up.up)
  have single : Single r := fun _ _ _ e k =>
    t.single _ _ _ (rel_pair.mp e).2.2 (rel_pair.mp k).2.2
  have law (p) (_ : p ∈ closedSet C) (f) (_ : f ∈ B) (e : pair p f ∈ r) :
      CodedLadder (closedSet C) p f := (t.exactAt _ _ _ (rel_pair.mp e).2.2).2.2.2
  have row (p : Tip C) : ∃ l : Ladder C p.val, ∃ f ∈ B,
      pair (ord p.val.val) f ∈ r ∧ ∀ y, y ∈ strand l ↔ ImageOn f y := by
    have pc := (set_decode C p.val).mpr p.property.1
    obtain ⟨f,k⟩ := t.covers _ ca _ pc (mt (meets_iff _).mp p.property.2)
    obtain ⟨_,_,fb,h⟩ := t.exactAt _ _ _ k
    obtain ⟨l,e⟩ := decode_ladder p h
    exact ⟨l,f,fb,rel_pair.mpr ⟨pc,fb,k⟩,e⟩
  choose F h using row
  refine ⟨F,⟨bundle_in_ground W hd hw hc t.pool.1 rm F h law single,?_⟩,?_⟩
  · intro p
    obtain ⟨f,fb,pf,ranges⟩ := h p
    exact ⟨f,W.down t.pool.1 fb,(t.exactAt _ _ _ (rel_pair.mp pf).2.2).2.2.2,ranges⟩
  intro p
  obtain ⟨f,_,pf,ranges⟩ := h p
  have e := (rel_pair.mp pf).2.2
  exact ⟨f,e,ranges,same_sequence p F (t.exactAt _ _ _ e).2.2.2 ranges⟩

end ClosedSites.Shared
end
