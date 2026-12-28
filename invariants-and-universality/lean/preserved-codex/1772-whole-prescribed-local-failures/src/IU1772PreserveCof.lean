import IU1772PreserveSquare
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem reindex (W : Space M) (rm : r ∈ M) (xm : X ∈ M) (ym : Y ∈ M)
    (ne : Nonvoid r) (b : Below M X Y) (fm : f ∈ M) (h : Cofinal X r f) :
    ∃ g ∈ M, Cofinal Y r g := by
  obtain ⟨k,km,q,p⟩ := b
  obtain ⟨a,ar,_⟩ := ne
  let R := pairSep (fun i z =>
    (∃ x ∈ X, pair x i ∈ k ∧ pair x z ∈ f) ∨ z = a ∧ ∀ x ∈ X, pair x i ∉ k) Y r
  have v := ((two xm km).cons fm).cons (W.down rm ar)
  have m : R ∈ M := relation W ym rm v _
    ((Test.someIn W (parameter v 2).up.up
      ((Test.edge W Slot.new Slot.new.up.up (parameter v 3).up.up.up).and
        (Test.edge W Slot.new Slot.new.up (parameter v 1).up.up.up))).or
      ((Test.eq Slot.new (parameter v 0).up.up).and (Test.every W (parameter v 2).up.up
        (Test.edge W Slot.new Slot.new.up.up (parameter v 3).up.up.up).not)))
  refine ⟨R,m,⟨rel_sub,?_⟩,?_⟩
  · intro i l
    by_cases yes : ∃ x ∈ X, pair x i ∈ k
    · obtain ⟨x,u,t⟩ := yes
      obtain ⟨z,b,d⟩ := h.1.2 _ u
      refine ⟨_,rel_pair.mpr ⟨l,(pair_mem_prod.mp (h.1.1 b)).2,.inl ⟨_,u,t,b⟩⟩,?_⟩
      intro y w
      rcases (rel_pair.mp w).2.2 with ⟨x',_,r,c⟩|⟨_,n⟩
      · exact d y (p _ _ _ r t ▸ c)
      exact (n _ u t).elim
    refine ⟨a,rel_pair.mpr ⟨l,ar,.inr ⟨rfl,fun _ h k => yes ⟨_,h,k⟩⟩⟩,?_⟩
    intro y w
    exact ((rel_pair.mp w).2.2.resolve_left fun ⟨x,u,t,_⟩ => yes ⟨x,u,t⟩).1
  intro z l
  obtain ⟨x,u,y,d,w,a⟩ := h.2 z l
  obtain ⟨i,s,_⟩ := q.2 _ u
  have t := (pair_mem_prod.mp (q.1 s)).2
  exact ⟨_,t,_,d,rel_pair.mpr ⟨t,d,.inl ⟨x,u,s,w⟩⟩,a⟩

theorem cof_initial (W : Space M) (rm : r ∈ M) (dm : D ∈ M) (a : Cof M r D) :
    Initial M D := by
  obtain ⟨o,⟨f,m,q⟩,p⟩ := a
  refine ⟨o,?_⟩
  intro j h b
  obtain ⟨y,u,_⟩ := q.1.2 j h
  have v := (pair_mem_prod.mp (q.1.1 u)).2
  exact p j h (reindex W rm dm (W.down dm h) ⟨_,v,rfl⟩ b m q)

theorem higher_index (W : Space M) (hn : Indexed M n) (r : Regular M n)
    (nt : n ∈ t) (tm : t ∈ M) (init : Initial M t) (room : ∃ D ∈ n, ∃ i, i ∈ D) :
    Indexed M t := by
  obtain ⟨D,dn,i,hi⟩ := room
  refine self_index W tm ⟨init,?_⟩
  intro f
  have h := f.2.2 _ nt
  obtain ⟨x,xn,l⟩ := h ⟨_,dn,rfl⟩
  obtain ⟨y,yn,xy⟩ := larger W (W.down hn.1 dn) dn hi hn.1 r xn
  rcases l.2.2 _ yn with k|k
  · exact mem_asymm xy k
  subst y
  exact mem_asymm xy xy

end MixedBV.Ground.Relative.Native.Signed.Fusion.Preserve
end
