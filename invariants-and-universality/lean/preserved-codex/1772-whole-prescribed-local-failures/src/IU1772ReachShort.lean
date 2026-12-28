import IU1772ReachOperations
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}

variable {Q : InternalForcing M} {G : Set P.Conditions} {m k' : Nat}


def Closed (N t U : ZFSet.{u}) := ∀ a ∈ N, a ⊆ U → SmallIn N t a → a ∈ U

theorem required (W : Space N) (tm : t ∈ N) (h : Closed N t U) :
    sectionH N t ⊆ U := by
  intro x l
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    obtain ⟨V,m,k,xv,s⟩ := (section_iff W).mp l
    have sub := k _ xv
    exact h _ (W.down m xv)
      (fun _ p => ih _ p (section_transitive W _ l p))
      (small_sub W tm s (W.down m xv) sub)

theorem needs_collection (W : Space N) (tm : t ∈ N) (ot : OrdinalSet t) (um : U ∈ N)
    (h : Closed N t U) : CheckFormula.Replace N (Ceiling.Point N t) := by
  obtain ⟨Y,q⟩ := W.power (W.prod tm tm)
  refine (replacement_iff W tm ot q).mpr ((bound_iff W tm ot q).mp ⟨U,um,?_⟩)
  intro z k
  obtain ⟨x,_,p⟩ := (mem_sep.mp k).2
  exact ⟨x,required W tm h (point_small W ot p),p⟩

def Bunch (N n U a : ZFSet.{u}) := a ∈ N ∧ a ⊆ U ∧ Below N a n

section
variable (W : Space N) (om : O ∈ N) (o : Digits O) (idx : Indexed N n)
    (os : O ⊆ n) (ord : OrdinalSet n) (nt : n ∈ t) (h : Closed N t U)

include W om in
theorem bunch_zero (o : Digits O) : Bunch N n U ∅ := by
  have m : (∅ : ZFSet.{u}) ∈ N := W.down om (o.mem 0)
  exact ⟨m,fun _ l => (notMem_empty _ l).elim,identity_below W m (fun _ l => (notMem_empty _ l).elim)⟩

include W om o idx os in
theorem bunch_step (p : Bunch N n U a) (xN : x ∈ N) (xu : x ∈ U) :
    Bunch N n U (insert x a) :=
  ⟨insert_mem W xN p.1,fun _ l => (mem_insert_iff.mp l).elim
    (fun e => e.symm ▸ xu) (fun k => p.2.1 k),below_insert W om o idx os p.1 p.2.2 xN⟩

include ord nt h in
theorem bunch_in (p : Bunch N n U a) : a ∈ U :=
  h _ p.1 p.2.1 ⟨n,nt,ord,p.2.2⟩

include W om o idx os ord nt h

theorem doubles (xm : x ∈ N) (xu : x ∈ U) (ym : y ∈ N) (yu : y ∈ U) :
    ({x,y} : ZFSet.{u}) ∈ U := by
  have a := bunch_step W om o idx os (bunch_zero W om o) ym yu
  have e : insert y (∅ : ZFSet.{u}) = {y} := by ext; simp
  rw [e] at a
  exact bunch_in ord nt h (bunch_step W om o idx os a xm xu)

theorem depth (m : Nat) : ∃ x ∈ N, x ∈ U ∧ Deep m x := by
  have empty : Bunch N n U ∅ := bunch_zero W om o
  have u := bunch_in ord nt h empty
  have em := empty.1
  have e : ({∅,∅} : ZFSet.{u}) = {∅} := by ext; simp
  have s : ({∅} : ZFSet.{u}) ∈ U := e ▸ doubles W om o idx os ord nt h em u em u
  have sm := singleton_mem W em
  have l : left ∈ U := doubles W om o idx os ord nt h sm s (W.double em em)
    (doubles W om o idx os ord nt h em u em u)
  have r : right ∈ U := doubles W om o idx os ord nt h sm s (W.double em sm)
    (doubles W om o idx os ord nt h em u sm s)
  have a := bunch_step W om o idx os empty em u
  have b := bunch_step W om o idx os a (W.pairing em em) l
  have c := bunch_step W om o idx os b (W.pairing em sm) r
  have wide : Wide (insert right (insert left (insert ∅ (∅ : ZFSet.{u})))) :=
    ⟨mem_insert_of_mem _ (mem_insert_of_mem _ (mem_insert _ _)),
      mem_insert_of_mem _ (mem_insert _ _),mem_insert _ _⟩
  induction m with
  | zero => exact ⟨_,c.1,bunch_in ord nt h c,wide⟩
  | succ m ih =>
    obtain ⟨x,xm,xu,w⟩ := ih
    have p := bunch_step W om o idx os c xm xu
    exact ⟨_,p.1,bunch_in ord nt h p,
      ⟨mem_insert_of_mem _ wide.1,mem_insert_of_mem _ wide.2.1,mem_insert_of_mem _ wide.2.2⟩,
      x,mem_insert _ _,w⟩
end

end MixedBV.Ground.Relative.Native.Signed.Fusion.Reach
end
