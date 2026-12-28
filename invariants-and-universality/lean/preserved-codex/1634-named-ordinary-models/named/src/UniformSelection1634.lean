import WitnessMixture1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) (W : TransitiveZFC M) {P : InternalForcing M}
    {K : ZFSet.{u}} {w : Nat → ZFSet.{u}}

def Arguments (P : InternalForcing M) (G : Set P.Conditions)
    (w : Nat → ZFSet.{u}) : Nat → ZFSet.{u} := fun i => val P G (w i)

theorem arguments_mem {G : Set P.Conditions} (hw : Names P w) :
    Params (extension P G) (Arguments P G w) :=
  fun i => (mem_extension P G _).mpr ⟨_,(hw i).1,(hw i).2,rfl⟩

include B W in
/-- A uniform choice of an actual name on the original forcing. Even when
the existential holds on only some generics, the same name works on all
generics on which it holds. -/
theorem uniform_selection (v : Square M K) (u : AtMost M K P.carrier)
    (hw : Names P w) (a : Sentence) :
    ∃ τ ∈ M, HereditaryName P τ ∧ ∀ G, Generic P G →
      (∃ d ∈ extension P G, Holds (extension P G) (push d (Arguments P G w)) a) →
        Holds (extension P G) (push (val P G τ) (Arguments P G w)) a := by
  have pc := P.carrier_mem
  have po := P.order_mem
  let H := relation omega P.carrier (fun _ p => Forces M P.carrier P.orderCode p w (.ex a))
  have hm : H ∈ M := by
    apply B.rel B.nat pc
    apply def_force (.ex a)
    · internal_def
    · internal_def
    · internal_def
    exact fun i => More.old (More.old (Param.const (hw i).1))
  obtain ⟨Z,z,d,sub,hit⟩ := row_selector B (P := P) v ⟨B.nat,v.omega_le B⟩ u hm
    (fun _ i p q l t => rel_mem.mpr ⟨i,q.property,force_mono B.axioms (.ex a) hw
      (s := q) (t := p) l (rel_mem.mp t).2.2⟩)
  have w' : Names P (fun i => w (i+1)) := fun _ => hw _
  have eq : push (w 0) (fun i => w (i+1)) = w := by funext i; cases i <;> rfl
  obtain ⟨Y,m,n,exist⟩ := forced_witnesses B W.ordinary
    (singleton_in B.space (hw 0).1) w' a
  have take := exist _ (mem_singleton.mpr rfl)
  rw [eq] at take
  let T := relation Z Y (fun x y => ∃ i ∈ M, ∃ p ∈ M, x = pair i p ∧
    Forces M P.carrier P.orderCode p (push y w) a)
  have tm : T ∈ M := by
    apply B.rel z.1 m
    apply existsGround
    apply existsGround
    apply Defin.conj
    · internal_def
    apply def_force a
    · internal_def
    · internal_def
    · exact .new
    rintro (_|i)
    · exact More.old (More.old More.new)
    exact More.old (More.old (More.old (More.old (Param.const (hw i).1))))
  obtain ⟨L,lm,o,b⟩ := W.choice m
  obtain ⟨F,fm,f,good⟩ := B.minimize z.1 m tm (by
    intro x j
    obtain ⟨i,s,p,k,rfl⟩ := mem_prod.mp (d.1 j)
    have t : Force P ⟨p,k⟩ w (.ex a) := (rel_mem.mp (sub j)).2.2
    rw [Force,Forces] at t
    obtain ⟨y,ym,c,r⟩ := t
    obtain ⟨a,l,t⟩ := take ⟨p,k⟩ ⟨y,ym,(certified P B.axioms ym).mp c,r⟩
    exact ⟨a,l,rel_mem.mpr ⟨j,l,i,B.transitive B.nat s,p,B.transitive pc k,rfl,t⟩⟩)
    o lm b
  obtain ⟨τ,t,h,e⟩ := mix_at_zero B W z.1 d m n fm f
  refine ⟨τ,t,h,?_⟩
  intro G g j
  have l : Holds (extension P G) (fun i => val P G (w i)) (.ex a) := by
    rw [Holds]
    exact j
  obtain ⟨p,i,y⟩ := (forcing_truth B.axioms g (.ex a) hw).mp l
  obtain ⟨q,k,s⟩ := (hit g ∅ omega_zero).mp ⟨p,i,rel_mem.mpr ⟨omega_zero,p.property,y⟩⟩
  obtain ⟨z,t',_⟩ := f.2 _ s
  obtain ⟨_,m',_,_,_,_,r,t⟩ := rel_mem.mp (good t')
  obtain ⟨rfl,rfl⟩ := pair_inj.mp r
  have v := (forcing_truth B.axioms g a (hw.more (B.transitive m m') (n z m'))).mpr
    ⟨q,k,t⟩
  have r : push (val P G z) (Arguments P G w) = fun i => val P G (push z w i) := by
    funext i; cases i <;> rfl
  rw [e G g q k s _ t',r]
  exact v

end IU1634.Internal
