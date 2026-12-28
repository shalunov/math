import ExactCofinality
/-! The zeroth through finite entries of the ground rank enumeration
in the last gap already exhaust the cofinality of the isolated cut. -/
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

theorem read_omega (hf : IsFunc Ω (ord α) f) :
    ∃ φ : ℕ → Ordinal.{u}, ∀ n, φ n < α ∧ pair (ord n) (ord (φ n)) ∈ f := by
  have get (n : ℕ) : ∃ y < α, pair (ord n) (ord y) ∈ f := by
    obtain ⟨z,h,_⟩ := hf.2 _ (nat_in n)
    obtain ⟨y,lt,rfl⟩ := element (pair_mem_prod.mp (hf.1 h)).2
    exact ⟨y,lt,h⟩
  choose φ h using get
  exact ⟨φ,h⟩

theorem no_finite_cofinal {F : ZFSet.{u}} (cf : α.cof = Cardinal.aleph0)
    (h : a ∈ Ω) (f : Cofinal a (ord α) F) : False := by
  obtain ⟨k,rfl⟩ := (natural _).mp h
  have lt : (k : Cardinal.{u}) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
  apply lt.not_ge
  rw [← cf]
  apply cof_bound (F := F)
  rwa [Cardinal.ord_natCast]

theorem forward_ground (W : Space M) (hd : ord δ ∈ M) (A : allowed M δ) :
    GroundClosed M (accumulation A.val) := by
  refine ⟨forward_mem W hd A.property,accumulation_closed _,?_⟩
  intro p
  have hit := p.property.1
  have iso := p.property.2
  have cf := isolated_countable A.val hit iso
  have lim := Reaches.limit hit
  have pm := code_mem W hd p.val.property
  obtain ⟨b,hb,stop⟩ := gap (mt subspace.mpr iso) lim.pos
  have bm := W.down pm (order_code.mpr hb)
  have v := two bm A.property
  obtain ⟨X,xm,h⟩ := select W pm v
    ((Test.mem (parameter v 0) input).and (Test.mem input (parameter v 1)))
  have sub : X ⊆ ord p.val.val := fun _ hz => ((h _).mp hz).1
  obtain ⟨a,am,_,oa,F,fm,e⟩ := listing W pm (ordinal_code _) xm sub
  have unbd : Cofinal a (ord p.val.val) F := by
    refine ⟨e.inject.1,?_⟩
    intro y hy
    obtain ⟨t,ht,rfl⟩ := element hy
    obtain ⟨_,⟨j,hj,rfl⟩,lo,hi⟩ := (reaches_iff.mp hit).2 (max t b) (max_lt ht hb)
    have jx := (h _).mpr ⟨order_code.mpr hi,order_code.mpr ((le_max_right _ _).trans_lt lo),
      (site_decode _ _).mpr hj⟩
    obtain ⟨i,ia,ij⟩ := (e.range _).mp jx
    exact ⟨i,ia,_,order_code.mpr hi,ij,.inr (order_code.mpr ((le_max_left _ _).trans_lt lo))⟩
  have wo := ordinal_code (ω : Ordinal.{u})
  have eq : a = Ω := by
    by_contra ne
    have wa : Ω ∈ a := by
      rcases comparable oa wo with l|r
      · exact (no_finite_cofinal cf (ord_cut oa wo l ne) unbd).elim
      exact ord_cut wo oa r (Ne.symm ne)
    have subw : Ω ⊆ a := fun _ m => oa.1 _ wa _ m
    obtain ⟨Z,_,func,agree⟩ := restrict_graph W fm e.inject.1 (W.down am wa) pm subw
      (fun _ _ _ k => (pair_mem_prod.mp (e.inject.1.1 k)).2)
    obtain ⟨φ,u⟩ := read_omega func
    have atN (n : ℕ) := (agree _ (nat_in n) _).mp (u n).2
    have incl (n : ℕ) := (h _).mp ((e.range _).mpr ⟨_,subw (nat_in n),atN n⟩)
    have inc : StrictMono φ := by
      intro m n lt
      have mn : (m : Ordinal.{u}) < n := by exact_mod_cast lt
      exact order_code.mp ((e.strict _ (subw (nat_in m)) _ (subw (nat_in n))
        _ (incl m).1 _ (incl n).1 (atN m) (atN n)).mp (order_code.mpr mn))
    obtain ⟨y,wy,_⟩ := e.inject.1.2 _ wa
    have yp := (pair_mem_prod.mp (e.inject.1.1 wy)).2
    obtain ⟨t,ht,rfl⟩ := element yp
    have le : (⨆ n, φ n) ≤ t := Ordinal.iSup_le_iff.mpr fun n => le_of_lt <|
      order_code.mp ((e.strict _ (subw (nat_in n)) _ wa _ (incl n).1 _ yp (atN n) wy).mp (nat_in n))
    have lo := (order_code.mp (incl 0).2.1).trans_le (Ordinal.le_iSup φ 0)
    have hi := le.trans_lt ht
    have reach : Reaches (position '' A.val) (⨆ n, φ n) := by
      refine reaches_iff.mpr ⟨bot_le.trans_lt lo,?_⟩
      intro x hx
      obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hx
      obtain ⟨j,hj,e⟩ := site_element.mp (incl n).2.2
      exact ⟨_,⟨j,hj,ord_unique e⟩,hn,(inc (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup φ _)⟩
    exact lo.not_ge (stop _ ⟨⟨_,hi.le.trans p.val.property⟩,reach,rfl⟩ hi)
  subst a
  exact ⟨wo,⟨F,fm,unbd⟩,fun _ h ⟨_,_,k⟩ => no_finite_cofinal cf h k⟩

end ClosedSites.Shared
end
