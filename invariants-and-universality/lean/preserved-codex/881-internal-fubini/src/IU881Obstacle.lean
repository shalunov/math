import IU881Modulus
/-! A coded, piecewise uniformly continuous obstruction. The law
is the original Fair predicate. No absolute Borel or external
countability principle enters the construction. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

variable {G B : M.obj} {p : Real M}

def consistent (p : Real M) (G B : M.obj) :=
  ∀ i j x y, live M G B i x → live M G B j y →
    degree (join p x) = degree (join p y) →
    degree (imageAt M B i x) = degree (imageAt M B j y)

def obstructs (p : Real M) (G B : M.obj) :=
  (Fair M fun x => ∃ n, live M G B n x) ∧
  (∀ n k : N M, ∃ l, continuity G B n k l) ∧
  consistent p G B ∧
  (∀ q : Real M, Fair M fun x => ∀ n, live M G B n x → ¬TLe (imageAt M B n x) q) ∧
  ∀ n x, live M G B n x → ¬TLe p (imageAt M B n x)

def failureCode (M : Model.{u}) := ∃ (p : Real M) (G B : M.obj), obstructs p G B

theorem code_from_base (ad : AD M) (h : missedBase M) : failureCode M := by
  obtain ⟨p,K,a,d,e⟩ := h
  obtain ⟨G,B,f,t⟩ := presentation ad a e
  refine ⟨p,G,B,f,modulus t,?_,?_,fun n x b => (t _ _ b).2.1⟩
  · intro i j x y u v s
    rw [← (t _ _ u).1,← (t _ _ v).1,obs,obs,s]
  intro q
  apply (escapes_lower ad d q).mono
  intro x b i u v
  apply b; rw [(t _ _ u).1]; exact (below_deg _ _).mpr v

def recorded (p : Real M) (G B a b : M.obj) :=
  ∃ i x, live M G B i x ∧ a = degree (join p x) ∧ b = degree (imageAt M B i x)

def extendMap (p : Real M) (G B a : M.obj) :=
  pick (degree (zeroTape M)) (recorded p G B a)

theorem extendV (p : Real M) (G B : M.obj) (a : V A f) :
    V A fun t => extendMap p G B (f t) := by
  apply V.pick (V.const _); apply D.exN; apply D.exR
  have x := RV.view (V.last A.up.up)
  have i := (Num.norm (V.last A.up)).up
  exact (liveD' G B i x).and ((a.up.up.up.eq (V.degree (joinV (RV.const _) x))).and
    ((V.last A).up.up.eq (V.degree (imageV B i x))))

theorem extend_mem (p : Real M) (G B a : M.obj) :
    M.mem (extendMap p G B a) (degrees M) := by
  unfold extendMap
  rcases (pick_iff (degree (zeroTape M)) (recorded p G B a) _).mp rfl with
    ⟨⟨i,x,_,_,e⟩,_⟩|⟨e,_⟩
  · rw [e]; exact in_degrees _
  · rw [e]; exact in_degrees _

theorem base_from_code (h : failureCode M) : missedBase M := by
  obtain ⟨p,G,B,d,_,s,u,v⟩ := h
  let K := graphOn M (degrees M) (extendMap p G B)
  have a := extendV p G B (V.root M)
  have t (i x) (e : live M G B i x) : obs K p x = degree (imageAt M B i x) := by
    unfold obs K; rw [rd_graph a (in_degrees _)]
    apply pick_spec (p:=recorded p G B (degree (join p x))) ⟨i,x,e,rfl,rfl⟩
    rintro _ ⟨j,y,g,r,rfl⟩
    exact s _ _ _ _ g e r.symm
  refine ⟨p,K,maps_graph a (fun _ _ => extend_mem _ _ _ _),?_,?_⟩
  · intro b g
    obtain ⟨x,⟨i,e⟩,r⟩ := realize (d.inter g)
    obtain ⟨z,⟨⟨j,w⟩,c⟩,l⟩ := realize ((d.inter g).inter (u (imageAt M B i x)))
    apply l j w
    exact ((degree_eq _ _).mp ((t j z w).symm.trans (c.trans (r.symm.trans (t i x e))))).1
  apply d.mono; rintro x ⟨n,b⟩
  rw [t n x b,below_deg]; exact v n x b

theorem code_equiv (ad : AD M) : failsSlice M ↔ failureCode M :=
  (slice_equiv ad).trans ⟨code_from_base ad,base_from_code⟩

end IU881.Freeze
