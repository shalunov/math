import IU1772UniformLocal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
open IUActualGroundForcing ZFSet Thin Spines Hulls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S B Z₀ Q Γ Ξ Ω Δ : ZFSet.{u}}


theorem correct_exists (W : Space N) (o : Digits O) (om : O ∈ N) (um : U ∈ N)
    (am : A ∈ N) (fm : F ∈ N) (dO : d ∈ O) :
    ∃ S ∈ N, S ⊆ prod d A ∧ Correct O U A F d S := by
  obtain ⟨m,rfl⟩ := (o.2 _).mp dO
  clear dO
  induction m with
  | zero =>
    exact ⟨∅,W.down om (o.mem 0),fun _ h => (notMem_empty _ h).elim,
      fun _ h => (notMem_empty _ h).elim⟩
  | succ m ih =>
    obtain ⟨S,sm,sub,c⟩ := ih
    let i := num.{u} m
    have im : i ∈ N := W.down om (o.mem m)
    let V := ZFSet.sep (Eval O U A F S i) A
    let R := S ∪ prod {i} V
    have r : R ∈ N := W.union sm (W.prod (singleton_mem W im) (eval_mem W om um am fm sm im o))
    have old (j) (ji : j ∈ i) (v : ZFSet.{u}) : pair j v ∈ R ↔ pair j v ∈ S := by
      rw [show R = S ∪ prod {i} V from rfl,mem_union,pair_mem_prod,mem_singleton]
      exact ⟨fun h => h.elim id (fun k => False.elim (by
        have l : j ∈ j := by rw [← k.1] at ji; exact ji
        exact mem_asymm l l)),Or.inl⟩
    have oi := o.1.sub (o.mem m)
    have b := num_step.{u} m
    refine ⟨R,r,?_,?_⟩
    · intro z h
      rcases mem_union.mp h with l|l
      · obtain ⟨x,k,y,p,rfl⟩ := mem_prod.mp (sub l)
        exact pair_mem_prod.mpr ⟨b.2.1 _ k,p⟩
      obtain ⟨x,k,y,p,rfl⟩ := mem_prod.mp l
      obtain rfl := mem_singleton.mp k
      exact pair_mem_prod.mpr ⟨b.1,(mem_sep.mp p).1⟩
    intro j l v va
    rcases b.2.2 _ l with ji|rfl
    · exact (old _ ji v).trans ((c _ ji v va).trans
        (eval_local (fun _ k _ _ => (old _ (oi.1 _ ji _ k) _).symm) va))
    refine Iff.trans ?_ (eval_local (S := S) (fun _ k _ _ => (old _ k _).symm) va)
    change pair i v ∈ S ∪ prod {i} V ↔ _
    rw [mem_union,pair_mem_prod,mem_singleton]
    refine ⟨fun h => h.elim (fun p => ?_) (fun p => (mem_sep.mp p.2).2),
      fun h => .inr ⟨rfl,mem_sep.mpr ⟨va,h⟩⟩⟩
    have l := (pair_mem_prod.mp (sub p)).1
    exact (mem_asymm l l).elim

theorem correct_agree (o : OrdinalSet d) (c : Correct O U A F d S)
    (b : Correct O U A F d R) (id' : i ∈ d) :
    ∀ v ∈ A, pair i v ∈ S ↔ pair i v ∈ R := by
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    intro v va
    exact (c _ id' _ va).trans ((eval_local (fun j ji => ih _ ji (o.1 _ id' _ ji)) va).trans
      (b _ id' _ va).symm)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
