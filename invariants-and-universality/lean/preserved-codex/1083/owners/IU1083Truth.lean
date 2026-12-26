import IU1083Finite
import IU1083Fusion

/-! Truth for all formulas over the concrete Cohen extension. Since the
identity tag substitution normalizes even malformed names, quantification
can range over the ground itself. -/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

namespace FO
variable {n k : ℕ}

def force (M C O : Z) {n : ℕ} : Form n → Env n → Z → Prop
  | .mem i j,e,p => DecisionFormula.Member M C O p (e i) (e j)
  | .eq i j,e,p => EqFormula.Forced M C O p (e i) (e j)
  | .conj a b,e,p => force M C O a e p ∧ force M C O b e p
  | .neg a,e,p => ∀ q ∈ C, pair q p ∈ O → ¬ force M C O a e q
  | .ex a,e,p => ∃ x ∈ M, force M C O a (Fin.cons x e) p

variable (B : Base M)

open Filter
theorem formula (φ : Form n) (C O p : Fin k) (u : Fin n → Fin k) :
    D (fun M e => force M (e C) (e O) φ (fun i => e (u i)) (e p)) := by
  induction φ generalizing k with
  | mem i j => simp only [force]; exact D.member _ _ _ _ _
  | eq i j => simp only [force]; exact D.forced _ _ _ _ _
  | conj a b h l => simp only [force]; exact (h C O p u).conj (l C O p u)
  | neg a ih =>
    simp only [force]
    apply D.allb
    apply D.imp
    · exact D.pairMem 0 p.succ O.succ
    · exact (ih C.succ O.succ 0 (fun i => (u i).succ)).neg
  | ex a ih =>
    simp only [force]
    apply D.ex
    have he (e : Env (k+1)) :
        (Fin.cons (e 0) (fun i => Fin.tail e (u i)) : Env _) =
          (fun i => e ((Fin.cons 0 (fun j => (u j).succ) : Fin _ → Fin (k+1)) i)) := by
      funext i
      cases i using Fin.cases <;> simp [Fin.tail]
    simp_rw [he]
    exact ih C.succ O.succ p.succ _

theorem sep {p : Z → Env (n+1) → Prop} (h : D p) :
    ∀ᶠ M in finiteZFC, Base M → ∀ (e : Env n), In M e → ∀ x ∈ M,
      x.sep (fun z => p M (Fin.cons z e)) ∈ M := by
  obtain ⟨φ,k⟩ := h
  filter_upwards [instance_holds (.sep φ)] with M H B e he x hx
  have eq : x.sep (fun z => p M (Fin.cons z e)) =
      x.sep (fun z => sat M φ (Fin.cons z e)) := by
    apply ZFSet.ext
    intro z
    rw [mem_sep,mem_sep]
    exact and_congr_right fun hz => (k M B _ (he.push (B.trans.mem_trans hz hx))).symm
  rw [eq]
  exact H e he x hx

def dec {M : Z} (φ : Form n) (e : Env n) (p : Z) :=
  force M words order φ e p ∨ force M words order (.neg φ) e p

def Decided (φ : Form n) (M : Z) :=
  ∀ e, In M e → words.sep (dec (M := M) φ e) ∈ M

theorem decide_mem (φ : Form n) : ∀ᶠ M in finiteZFC, Base M → Decided φ M := by
  have h := (formula φ (1 : Fin (n+3)) 2 0 (fun i => i.succ.succ.succ)).disj
    (formula (.neg φ) (1 : Fin (n+3)) 2 0 (fun i => i.succ.succ.succ))
  filter_upwards [sep h] with M hM B e he
  have k := hM B _ ((he.push B.order_in).push B.nodes_in) _ B.nodes_in
  unfold dec
  simpa only [Fin.cons_zero,Fin.cons_succ,show (1 : Fin (n+3)) = (0 : Fin (n+2)).succ from rfl,
    show (2 : Fin (n+3)) = (0 : Fin (n+1)).succ.succ from rfl] using k

abbrev Forces (B : Base M) (φ : Form n) (e : Env n) (p : B.P.Conditions) :=
  force M B.P.carrier B.P.orderCode φ e p.val

theorem mono (φ : Form n) (e : Env n) (he : In M e) {p q : B.P.Conditions}
    (k : B.P.le q p) (h : Forces B φ e p) : Forces B φ e q := by
  induction φ generalizing p q with
  | eq i j =>
    have t := fun r => internalEq_iff B.P (B.model.eqFragment B.P) r (he i) (he j)
    simp only [Forces,force,t] at h ⊢
    exact atomicForcesEq_mono k h
  | mem i j =>
    have t := fun r => DecisionFormula.member_iff B.P (B.model.eqFragment B.P) r (he i) (he j)
    simp only [Forces,force,t] at h ⊢
    exact atomicForcesMem_mono k h
  | conj a b u v =>
    simp only [Forces,force] at h ⊢
    exact ⟨u _ he k h.1,v _ he k h.2⟩
  | neg a _ =>
    simp only [Forces,force] at h ⊢
    exact fun r hr hrq => h _ hr (B.P.trans (p := ⟨r,hr⟩) hrq k)
  | ex a ih =>
    simp only [Forces,force] at h ⊢
    obtain ⟨x,hx,t⟩ := h
    exact ⟨x,hx,ih _ (he.push hx) k t⟩

structure Cleanup (B : Base M) : Prop where
  move : MoveClosure B.P
  tags : tagGraph B.P id ∈ M

theorem val_mem (A : Cleanup B) (G : Set B.P.Conditions) {x} (hx : x ∈ M) :
    val B.P G x ∈ extension B.P G := by
  exact (mem_extension ..).mpr ⟨_,moveName_mem B.P id A.move A.tags hx,
    moveName_hereditary B.P id x,(val_moveName B.P id (G := G) (H := G) (fun _ => Iff.rfl) x).symm⟩

def envVal (B : Base M) (G : Set B.P.Conditions) (e : Env n) : Env n :=
  fun i => val B.P G (e i)

theorem env_cons (G : Set B.P.Conditions) (e : Env n) (x : Z) :
    envVal B G (Fin.cons x e : Env (n+1)) = Fin.cons (val B.P G x) (envVal B G e) := by
  funext i
  cases i using Fin.cases <;> simp [envVal]

def Need {n : ℕ} : Form n → Z → Prop
  | .mem _ _,_ | .eq _ _,_ => True
  | .conj a b,M => Need a M ∧ Need b M
  | .neg a,M => Need a M ∧ Decided a M
  | .ex a,M => Need a M

theorem need (φ : Form n) : ∀ᶠ M in finiteZFC, Base M → Need φ M := by
  induction φ with
  | mem | eq => simp [Need]
  | conj a b ih jh =>
    filter_upwards [ih,jh] with M h k B
    exact ⟨h B,k B⟩
  | neg a ih =>
    filter_upwards [ih,decide_mem a] with M h k B
    exact ⟨h B,k B⟩
  | ex a ih => simpa only [Need] using ih

theorem truth (A : Cleanup B)
    {G : Set B.P.Conditions} (hg : Generic B.P G)
    (φ : Form n) (T : Need φ M) (e : Env n) (he : In M e) :
    sat (extension B.P G) φ (envVal B G e) ↔ ∃ p ∈ G, Forces B φ e p := by
  induction φ with
  | eq i j =>
    simp only [sat,Forces,force,envVal,internalEq_iff B.P (B.model.eqFragment B.P) _ (he i) (he j)]
    exact ground_atomic_eq B.P B.model hg (he i) (he j)
  | mem i j =>
    simp only [sat,Forces,force,envVal,DecisionFormula.member_iff B.P
      (B.model.eqFragment B.P) _ (he i) (he j)]
    exact ground_atomic_mem B.P B.model hg (he i) (he j)
  | conj a b u v =>
    rw [Need] at T
    rw [sat,u T.1 e he,v T.2 e he]
    constructor
    · rintro ⟨⟨p,hp,t⟩,⟨q,hq,s⟩⟩
      obtain ⟨r,hr,h,k⟩ := hg.directed hp hq
      exact ⟨r,hr,by rw [Forces,force]; exact ⟨mono B a _ he h t,mono B b _ he k s⟩⟩
    · rintro ⟨p,hp,t⟩
      rw [Forces,force] at t
      exact ⟨⟨p,hp,t.1⟩,⟨p,hp,t.2⟩⟩
  | ex a ih =>
    rw [Need] at T
    specialize ih T
    rw [sat]
    constructor
    · rintro ⟨x,hx,t⟩
      obtain ⟨σ,hσ,_,rfl⟩ := (mem_extension ..).mp hx
      rw [← env_cons] at t
      obtain ⟨p,hp,k⟩ := (ih _ (he.push hσ)).mp t
      exact ⟨p,hp,by rw [Forces,force]; exact ⟨σ,hσ,k⟩⟩
    · rintro ⟨p,hp,t⟩
      rw [Forces,force] at t
      obtain ⟨σ,hσ,k⟩ := t
      have r := (ih _ (he.push hσ)).mpr ⟨p,hp,k⟩
      rw [env_cons] at r
      exact ⟨_,val_mem B A G hσ,r⟩
  | neg a ih =>
    rw [Need] at T
    rw [sat,ih T.1 e he]
    constructor
    · intro hn
      obtain ⟨p,hp,t⟩ := hg.meets (T.2 e he) (fun _ h => (mem_sep.mp h).1)
        (by
          intro p
          by_cases h : ∃ q : B.P.Conditions, B.P.le q p ∧ Forces B a e q
          · obtain ⟨q,k,t⟩ := h
            exact ⟨q,k,mem_sep.mpr ⟨q.property,.inl t⟩⟩
          · refine ⟨p,B.P.refl p,mem_sep.mpr ⟨p.property,.inr ?_⟩⟩
            rw [force]
            exact fun q hq k t => h ⟨⟨q,hq⟩,k,t⟩)
      exact ⟨p,hp,((mem_sep.mp t).2).resolve_left (fun k => hn ⟨p,hp,k⟩)⟩
    · rintro ⟨p,hp,t⟩ ⟨q,hq,k⟩
      obtain ⟨r,_,u,v⟩ := hg.directed hp hq
      rw [Forces,force] at t
      exact t _ r.property u (mono B a e he v k)

end FO

end IU1083
