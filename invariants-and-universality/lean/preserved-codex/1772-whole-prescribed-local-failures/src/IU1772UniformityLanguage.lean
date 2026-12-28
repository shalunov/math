import IU1772UniformityLabel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Language (N O C : ZFSet.{u}) :=
  (∀ c ∈ C, ∃ φ, Encodes c φ) ∧ (∀ φ, ∃ c ∈ C, Encodes c φ) ∧
  ∃ D, Scripts N O D ∧ C ⊆ D

theorem fixed_language (W : Space M) (om : O ∈ M) (o : Digits O) :
    ∃ C ∈ M, ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O C := by
  obtain ⟨C,p,k⟩ := scripts W o om
  refine ⟨C,p.1,?_⟩
  intro N V₀ sub
  obtain ⟨D,d,_⟩ := scripts V₀ o (sub om)
  refine ⟨fun _ q => Uniform.decoded o p k q,complete W om o p,D,d,?_⟩
  intro c cc
  obtain ⟨i,F,rfl⟩ := k _ cc
  obtain ⟨q,m,r⟩ := (p.2 i F).mp cc
  exact (d.2 i F).mpr ⟨q,sub m,r⟩

def InEnvs (N O U A : ZFSet.{u}) := ∀ v ∈ N, v ∈ A ↔ IsFunc O U v

theorem env_iff (W : Space N) (am : A ∈ N) : InEnvs N O U A ↔ Envs N O U A :=
  ⟨fun p => ⟨am,fun _ => ⟨fun l => ⟨W.down am l,(p _ (W.down am l)).mp l⟩,
    fun ⟨m,b⟩ => (p _ m).mpr b⟩⟩,
   fun e _ k => (e.2 _).trans (and_iff_right k)⟩

def Internal (N O C U Y : ZFSet.{u}) :=
  Y ⊆ U ∧ ∀ A ∈ N, InEnvs N O U A → ∀ B ∈ N, InEnvs N O Y B →
    ∀ c ∈ C, ∀ v ∈ B, Accept N O Y B c v ↔ Accept N O U A c v

theorem answer (W : Space N) (o : Digits O) (om : O ∈ N) (um : U ∈ N)
    (e : Envs N O U A) (l : Language N O C) (cc : c ∈ C) (va : v ∈ A)
    {φ : Sentence} {a : Nat → ZFSet.{u}} (code : Encodes c φ) (r : Stores v a) :
    Accept N O U A c v ↔ Holds U a φ := by
  obtain ⟨D,d,k⟩ := l.2.2
  refine Iff.trans ?_ (truth_read W o om um e d (k cc) va code r)
  exact ⟨fun h => rel_pair.mpr ⟨k cc,va,h⟩,fun h => (rel_pair.mp h).2.2⟩

theorem internal_iff (W : Space N) (o : Digits O) (om : O ∈ N)
    (um : U ∈ N) (ym : Y ∈ N) (l : Language N O C) :
    Internal N O C U Y ↔ ElementaryIn Y U := by
  have approx (B) (b : Envs N O Y B) (k : Nat) (a : Nat → ZFSet.{u}) (m : Params Y a) :
      ∃ v ∈ B, ∃ w, Stores v w ∧ Elementary.Agree k a w := by
    induction k generalizing a with
    | zero =>
      obtain ⟨v,vb,p⟩ := constant W o om ym b (m 0)
      exact ⟨v,vb,_,p,fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨v,vb,w,l,r⟩ := ih (fun i => a (i+1)) (fun _ => m _)
      obtain ⟨v',vb',g⟩ := has_push W o om ym b vb (m 0)
      refine ⟨_,vb',_,push_stores o b vb vb' (m 0) l g,?_⟩
      intro i f
      cases i with
      | zero => rfl
      | succ i => exact r i (Nat.lt_of_succ_lt_succ f)
  have grow {A B v} (a : Envs N O U A) (b : Envs N O Y B) (s : Y ⊆ U)
      (m : v ∈ B) : v ∈ A := by
    obtain ⟨p,f⟩ := (b.2 _).mp m
    refine (a.2 _).mpr ⟨p,?_,f.2⟩
    intro z k
    obtain ⟨i,q,y,r,rfl⟩ := mem_prod.mp (f.1 k)
    exact pair_mem_prod.mpr ⟨q,s r⟩
  constructor
  · rintro ⟨s,q⟩
    obtain ⟨A,a⟩ := envs W om um
    obtain ⟨B,b⟩ := envs W om ym
    refine ⟨s,?_⟩
    intro φ w m
    obtain ⟨c,cc,p⟩ := l.2.1 φ
    obtain ⟨v',vb',r,d,t⟩ := approx B b (width φ) w m
    rw [locality Y φ t,locality U φ t,← answer W o om ym b l cc vb' p d,
      ← answer W o om um a l cc (grow a b s vb') p d]
    exact q _ a.1 ((env_iff W a.1).mpr a) _ b.1 ((env_iff W b.1).mpr b) _ cc _ vb'
  rintro ⟨s,q⟩
  refine ⟨s,?_⟩
  intro A am ea B bm eb c cc v vb
  have a := (env_iff W am).mp ea
  have b := (env_iff W bm).mp eb
  obtain ⟨w,k⟩ := b.read o vb
  obtain ⟨φ,p⟩ := l.1 c cc
  rw [answer W o om ym b l cc vb p k,answer W o om um a l cc (grow a b s vb) p k]
  exact q _ _ (k.in_U ((b.2 _).mp vb).2)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end
