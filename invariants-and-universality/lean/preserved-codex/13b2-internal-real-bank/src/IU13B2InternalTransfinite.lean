import IUBankBoolean

/-! §13.B.2, internal transfinite real-bank component of the reflection argument.
This is not the large-cardinal consistency theorem. -/

set_option autoImplicit false
set_option warningAsError true
namespace IU16410.ZFCModel.Bank13B2
open IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}


variable {E : ZFCModel.{u}}

namespace Inclusion
variable (e : Inclusion M E)

theorem zero : e.j M.empty = E.empty := by
  apply E.laws.ext
  intro t
  rw [e.members]
  exact ⟨fun ⟨x,h,_⟩ => (M.laws.empty_spec x h).elim,
    fun h => (E.laws.empty_spec _ h).elim⟩

theorem succ (x : M.obj) : e.j (M.succ x) = E.succ (e.j x) := by
  apply E.laws.ext
  intro t
  rw [e.members,E.mem_succ,e.members]
  constructor
  · rintro ⟨z,h,rfl⟩
    rcases (M.mem_succ _ _).mp h with b|b
    · exact .inl ⟨z,b,rfl⟩
    · exact .inr (congrArg _ b)
  · rintro (⟨z,h,rfl⟩|h)
    · exact ⟨z,(M.mem_succ _ _).mpr (.inl h),rfl⟩
    · exact ⟨x,(M.mem_succ _ _).mpr (.inr rfl),h.symm⟩

theorem natural : e.j M.omega = E.omega := by
  have low : E.sub E.omega (e.j M.omega) := by
    apply E.laws.infinity.2
    constructor
    · rw [← e.zero]
      exact (e.mem _ _).mpr M.laws.infinity.1.1
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp ht
      rw [← e.succ]
      exact (e.mem _ _).mpr (M.laws.infinity.1.2 _ hx)
  apply E.laws.ext
  intro t
  refine ⟨?_,low t⟩
  intro ht
  apply Classical.byContradiction
  intro no
  obtain ⟨B,hB⟩ := E.cut (e.j M.omega) (E.env E.omega)
    (fun s => ¬E.mem (s 0) (s 1)) (by int16410)
  change ∀ i, E.mem i B ↔ E.mem i (e.j M.omega) ∧ ¬E.mem i E.omega at hB
  obtain ⟨z,hz,min⟩ := E.laws.foundation _ (nonempty_set ((hB _).mpr ⟨ht,no⟩))
  obtain ⟨zw,out⟩ := (hB _).mp hz
  obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp zw
  apply out
  rcases M.pred _ hn with rfl|⟨m,hm,rfl⟩
  · rw [e.zero]
    exact E.laws.infinity.1.1
  · rw [e.succ]
    apply E.laws.infinity.1.2
    exact Classical.byContradiction fun h =>
      min _ ((e.mem _ _).mpr ((M.mem_succ _ _).mpr (.inr rfl)))
        ((hB _).mpr ⟨(e.mem _ _).mpr hm,h⟩)

end Inclusion

variable {P L T D N A : M.obj}

/-- The intermediate model has the same natural numbers. It need only
contain the actual cut filter. The column index is the image of ground ω₁,
so this theorem does not silently assume preservation of ω₁. -/
def atStage (M : ZFCModel.{u}) (N Q a : M.obj) (G : M.obj → Prop) :=
  ∀ (E : ZFCModel.{u}) (e : Inclusion M E) (H : E.obj),
    (∀ p, M.mem p Q → (E.mem (e.j p) H ↔ G p)) →
    ∃ Z, output E (e.j a) (e.j M.omegaOne) E.omega Z ∧
      ∀ x, M.mem x a → ∀ i, M.mem i M.omegaOne → ∀ n, M.mem n M.omega →
        (E.mem (e.j n) (E.app (E.app Z (e.j x)) (e.j i)) ↔
          read M G (M.app N x) (M.ordered i n))

/-- N is any internal ω₂-list of relations of pairs ((i,n),p). Entries
outside the index and forcing domains have no effect. For each internal club
there is one earlier cut, of cofinality ω₁, giving the same reads for the
whole prefix, for every generic, in one sequence Z of real banks. -/
theorem internal_transfinite_real_bank
    (it : Iteration M P L T D) (hc : chain M P L)
    (hN : M.Map N M.omegaTwo A) :
    ∃ I F Y B, M.Product M.omegaOne M.omega I ∧ M.Map F M.omegaTwo Y ∧
      M.Map B M.omegaTwo M.omegaTwo ∧ system M P L I N F B ∧
      ∀ C, Club M C → ∃ a Q W, M.mem a C ∧ M.Cofinality M.omegaOne a ∧
        closedUnder M B a ∧ Cut M P a Q ∧ atCut M Q I a W ∧
        (∀ x, M.mem x a → M.app W x = M.app F x) ∧
        (∀ x, M.mem x a → ∀ i, M.mem i I →
          reflected M P L a Q (M.app N x) i (M.app (M.app W x) i)) ∧
        ∀ G, Meets M P L G →
          Meets M Q L (fun p => G p ∧ M.mem p Q) ∧
          (∀ x, M.mem x a → ∀ i, M.mem i I →
            (read M G (M.app N x) i ↔ readEarly M (fun p => G p ∧ M.mem p Q) W x i)) ∧
          atStage M N Q a G := by
  obtain ⟨I,hI⟩ := M.cartesian M.omegaOne M.omega
  obtain ⟨F,Y,B,hF,hB,sys,choose⟩ :=
    transfinite_bank it.orderOn hc it.supports it.projections hI hN
  refine ⟨I,F,Y,B,hI,hF,hB,sys,?_⟩
  intro C hC
  obtain ⟨a,Q,W,ha,cf,cl,q,w,equal,same⟩ := choose C hC
  refine ⟨a,Q,W,ha,cf,cl,q,w,equal,?_,?_⟩
  · intro x hx i hi
    have a2 := hC.sub _ ha
    have u := (sys x (M.laws.omegaTwo_spec.1.1.1 _ a2 _ hx)).1.2 i hi
    rw [← equal x hx] at u
    obtain ⟨S,hS,hw⟩ := w
    have m := (hS _).mp (hw.2 _ hx).1
    exact reflect_truth it a2 q u ((M.laws.power_spec _ _).mp (m.2 _ hi).1)
  intro G hg
  obtain ⟨generic,eq⟩ := same G hg
  refine ⟨generic,eq,?_⟩
  intro E e H trace
  obtain ⟨Z,z,cells⟩ := evaluate_cut w hI e H
  rw [e.natural] at z
  refine ⟨Z,z,?_⟩
  intro x hx i hi n hn
  rw [cells _ hx _ hi _ hn,eq _ hx _ ((hI _).mpr ⟨i,n,hi,hn,rfl⟩)]
  constructor
  · rintro ⟨p,⟨g,t⟩,b⟩
    exact ⟨p,⟨(trace p t).mp g,t⟩,b⟩
  · rintro ⟨p,⟨g,t⟩,b⟩
    exact ⟨p,⟨(trace p t).mpr g,t⟩,b⟩

end IU16410.ZFCModel.Bank13B2
