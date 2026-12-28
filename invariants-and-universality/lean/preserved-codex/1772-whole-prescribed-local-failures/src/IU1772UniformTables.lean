import IU1772UniformSkolem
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


theorem constant (W : Space N) (o : Digits O) (om : O ∈ N) (um : U ∈ N)
    (e : Envs N O U A) (xu : x ∈ U) :
    ∃ v ∈ A, Stores v (fun _ => x) := by
  refine ⟨prod O {x},(e.2 _).mpr ⟨W.prod om (singleton_mem W (W.down um xu)),?_,?_⟩,
    fun i => pair_mem_prod.mpr ⟨o.mem i,mem_singleton.mpr rfl⟩⟩
  · intro z m
    obtain ⟨i,io,y,l,rfl⟩ := mem_prod.mp m
    exact pair_mem_prod.mpr ⟨io,(mem_singleton.mp l).symm ▸ xu⟩
  intro i io
  exact ⟨x,pair_mem_prod.mpr ⟨io,mem_singleton.mpr rfl⟩,fun y p =>
    mem_singleton.mp (pair_mem_prod.mp p).2⟩

def CorrectChoice (U A C F s H : ZFSet.{u}) :=
  ∀ c ∈ C, ∀ v ∈ A, ∀ φ, Encodes c φ → ∀ a, Stores v a →
    (∀ x, pair (pair c v) x ∈ H ↔ First U F s x a φ) ∧
    (Holds U a (.ex φ) ↔ ∃! x, pair (pair c v) x ∈ H)

def Tables (N U : ZFSet.{u}) :=
  ∃ O ∈ N, Digits O ∧ ∃ A, Envs N O U A ∧
    (∀ v ∈ A, ∃ a, Stores v a) ∧ (∀ x ∈ U, ∃ v ∈ A, Stores v (fun _ => x)) ∧
    (∀ v ∈ A, ∀ x ∈ U, ∃ w ∈ A, Pushes O U v x w) ∧
    ∃ C, Scripts N O C ∧ (∀ c ∈ C, ∃ φ, Encodes c φ) ∧
    (∀ φ, ∃ c ∈ C, Encodes c φ) ∧
    ∃ T ∈ N, T ⊆ prod C A ∧ CorrectTruth U A C T ∧
    ∃ s ∈ N, Infinite N s ∧ ∃ F ∈ N, Injects U s F ∧
    ∃ H ∈ N, H ⊆ prod (prod C A) U ∧ Single H ∧ CorrectChoice U A C F s H

theorem uniform_tables (W : Space N) (om : O ∈ N) (o : Digits O)
    (idx : Indexed N U) : Tables N U := by
  obtain ⟨um,s,sm,sinf,F,fm,fn⟩ := idx
  obtain ⟨A,e⟩ := envs W om um
  obtain ⟨C,b,q⟩ := scripts W o om
  let T := truth N O U A C
  have tm : T ∈ N := truth_mem W o om um e b
  have tr : CorrectTruth U A C T := fun _ cc _ va _ h _ r => truth_read W o om um e b cc va h r
  let R := candidates N O U A C T
  have rm : R ∈ N := candidates_mem W o om um e.1 b.1 tm
  let H := skolem R U F s C A
  have hm : H ∈ N := skolem_mem W rm um fm sm b.1 e.1
  have read : CorrectChoice U A C F s H := by
    intro c cc v va φ h a r
    have eq (x) : pair (pair c v) x ∈ H ↔ First U F s x a φ :=
      skolem_read cc va (fun _ => candidates_read W o om um e b.1 tr cc va h r)
    refine ⟨eq,?_⟩
    simp only [eq]
    exact first_exists sinf.1.1 fn
  refine ⟨O,om,o,A,e,fun _ hv => e.read o hv,fun _ h => constant W o om um e h,
    fun _ va _ xu => has_push W o om um e va xu,C,b,fun _ cc => decoded o b q cc,
    complete W om o b,T,tm,fun _ l => rel_sub l,tr,s,sm,sinf,F,fm,fn,H,hm,fun _ l => rel_sub l,
    ?_,read⟩
  intro i x y k l
  obtain ⟨c,cc,v,va,rfl⟩ := mem_prod.mp (rel_pair.mp k).1
  obtain ⟨φ,h⟩ := decoded o b q cc
  obtain ⟨a,r⟩ := e.read o va
  have eq := (read _ cc _ va _ h _ r).1
  exact first_unique sinf.1.1 fn ((eq _).mp k) ((eq _).mp l)

theorem tables_above (W : Space N) (tm : t ∈ N) (ot : OrdinalSet t) (high : High t t)
    (xt : x ∈ t) (idx : Indexed N U) : Tables N U := by
  obtain ⟨_,om,o,_⟩ := digits W tm ot high xt
  exact uniform_tables W om o idx

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniform
end
