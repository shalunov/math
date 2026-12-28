import IU1772CeilingClosure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


theorem ordinals (W : Space N) (cm : χ ∈ N) (oc : OrdinalSet χ)
    (h : ClosedShort N χ) : χ ⊆ sectionH N χ := by
  intro x xc
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    have xm := W.down cm xc
    exact h _ xm (fun _ m => ih _ m (oc.1 _ xc _ m))
      ⟨x,xc,oc.sub xc,identity_below W xm (fun _ k => k)⟩

theorem unordered (W : Space N) (oc : OrdinalSet χ) (sc : s ∈ χ)
    (om : O ∈ N) (o : Digits O) (i : Indexed N s) (os : O ⊆ s)
    (h : ClosedShort N χ) (u : x ∈ sectionH N χ) (v : y ∈ sectionH N χ) :
    ({x,y} : ZFSet.{u}) ∈ sectionH N χ := by
  have xm := (mem_sep.mp u).1
  have ym := (mem_sep.mp v).1
  have m : (∅ : ZFSet.{u}) ∈ N := W.down om (o.mem 0)
  have k : Below N ∅ s := identity_below W m (fun _ t => (notMem_empty _ t).elim)
  have l : Below N {y} s := by
    have e : insert y (∅ : ZFSet.{u}) = {y} := by ext; simp
    rw [← e]
    exact below_insert W om o i os m k ym
  refine h _ (W.double xm ym) ?_ ⟨s,sc,oc.sub sc,
    below_insert W om o i os (singleton_mem W ym) l xm⟩
  intro z q
  exact (mem_pair.mp q).elim (fun e => e.symm ▸ u) (fun e => e.symm ▸ v)

def PairClosed (U : ZFSet.{u}) := ∀ x ∈ U, ∀ y ∈ U, pair x y ∈ U

theorem pairs (W : Space N) (oc : OrdinalSet χ) (sc : s ∈ χ)
    (om : O ∈ N) (o : Digits O) (i : Indexed N s) (os : O ⊆ s)
    (h : ClosedShort N χ) : PairClosed (sectionH N χ) := by
  intro x u y v
  have p := unordered W oc sc om o i os h u u
  have e : ({x,x} : ZFSet.{u}) = {x} := by ext; simp
  rw [e] at p
  exact unordered W oc sc om o i os h p (unordered W oc sc om o i os h u v)

theorem graph_size (W : Space N) (ii : Indexed N i) (fm : F ∈ N) (fn : IsFunc i U F) :
    Below N F i := by
  let R := pairSep (fun y j => ∃ x ∈ N, y = pair j x) F i
  have v := two fm ii.1
  have rm : R ∈ N := relation W fm ii.1 v _
    (Test.pairIs W Slot.new.up Slot.new Slot.new.up.up).ex
  refine thin_relation W fm ii rm ?_ ?_
  · intro y k
    obtain ⟨j,ji,x,_,rfl⟩ := mem_prod.mp (fn.1 k)
    exact ⟨j,ji,rel_pair.mpr ⟨k,ji,x,edge_right W fm k,rfl⟩⟩
  intro x y j k l
  obtain ⟨xf,ji,a,_,rfl⟩ := rel_pair.mp k
  obtain ⟨yf,_,b,_,rfl⟩ := rel_pair.mp l
  exact congrArg (pair j) ((fn.2 _ ji).unique xf yf)

def ShortGraphs (N χ U : ZFSet.{u}) :=
  ∀ i ∈ χ, ∀ F ∈ N, IsFunc i U F → F ∈ U

theorem histories (W : Space N) (idx : Indexed N χ) (oc : OrdinalSet χ)
    (h : ClosedShort N χ) (p : PairClosed (sectionH N χ)) :
    ShortGraphs N χ (sectionH N χ) := by
  intro i k F m fn
  refine h _ m ?_ ⟨i,k,oc.sub k,graph_size W (indexed_part W idx oc k) m fn⟩
  intro y l
  obtain ⟨j,ji,x,xu,rfl⟩ := mem_prod.mp (fn.1 l)
  exact p _ (ordinals W idx.1 oc h (oc.1 _ k _ ji)) _ xu

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
