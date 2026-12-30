import RR.ModelComplete
import RR.ModelDegreeGraph

/-! The model branch uses precisely the quantifiers and oracle relation of
A.4.3. No standardness of the model's natural numbers is used. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace FirstJump.Internal
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500

def Cofinal (P : Real M → Prop) := ∀ b, ∃ x, TLe b x ∧ P x
def Above (F : Real M → M.obj) (x : Real M) :=
  ∃ y : Real M, F x = degree y ∧ TLe x y
def Interval (F : Real M → M.obj) (x : Real M) :=
  ∃ y : Real M, F x = degree y ∧ TLe x y ∧ TLe y (jump x)
def AboveJump (F : Real M → M.obj) (x : Real M) :=
  ∃ y : Real M, F x = degree y ∧ TLe (jump x) y
def Shared (F : Real M → M.obj) (x : Real M) :=
  ∃ y r : Real M, F x = degree y ∧ MartinLof x r ∧ TLe r (jump x) ∧ TLe r y
def Nonbase (F : Real M → M.obj) (x : Real M) :=
  ∃ y d : Real M, F x = degree y ∧ TLe d (jump x) ∧ TLe d y ∧
    ¬∃ z : Real M, MartinLof (join x d) z ∧ TLe d (join x z)

def BothPrograms (x y m : Real M) :=
  ∃ (a b : Fn M) (V W : Real M), Computes (bit y) a ∧ Enumerates a V ∧
    Computes (bit (jump x)) b ∧ Enumerates b W ∧ Budget W ∧
    ∀ j, OpenAt V j m ∧ ∀ r, OpenAt V j r → OpenAt W j r

variable {x r : Real M} {F : Real M → M.obj}

theorem cone_cofinal {P : Real M → Prop} (p : OnCone P) : Cofinal P := by
  obtain ⟨c,h⟩ := p
  exact fun b => ⟨join b c,join_l _ _,h _ (join_r _ _)⟩

theorem cofinal_cone {P Q : Real M → Prop} (p : Cofinal P) (q : OnCone Q) :
    Cofinal (fun x => P x ∧ Q x) := by
  obtain ⟨c,h⟩ := q
  intro b
  obtain ⟨a,v,g⟩ := p (join b c)
  exact ⟨a,(join_l _ _).trans v,g,h a ((join_r _ _).trans v)⟩

/-- Uniform in the input of one program. Its row can be chosen after x. -/
theorem index_of_check {P : N M → Prop} (h : Check (bit x) P) :
    ∃ e : N M, ∀ i, P i ↔ Halts x (cp e i) := by
  obtain ⟨e,v⟩ := Finite.compile (h.pre ident.left)
  refine ⟨e,fun i => ?_⟩
  constructor
  · intro p
    obtain ⟨t,s,g⟩ := (v (cp i 0) 0).mpr (by simp only [lo_cp,zero_test,p])
    exact ⟨cp t 0,by simp only [HaltCert,lo_cp,hi_cp]; exact ⟨s,g⟩⟩
  rintro ⟨t,s,g⟩
  rw [lo_cp,hi_cp] at g
  have a := (v _ _).mp ⟨_,s,g⟩
  simpa only [lo_cp,zero_test] using a

theorem jump_strict (x : Real M) : ¬ TLe (jump x) x := by
  intro h
  have d : Check (bit x) (fun i => ¬Halts x (cp i i)) := by
    apply (Check.eq (Computes.ap h (ident.pair ident)) (kon 1)).neg.congr
    intro i
    rw [jump_spec]
  obtain ⟨e,v⟩ := index_of_check d
  have n : ¬Halts x (cp e e) := fun a => (v e).mpr a a
  exact n ((v e).mp n)

theorem random_not_computed (h : MartinLof x r) : ¬ TLe r x := by
  intro a
  obtain ⟨e,u⟩ := index_of_check (Check.eq (Computes.self (bitIn x)) (kon 1))
  have v := RR.Internal.relative_complete (TLe.refl x) (e:=e) u a h
  exact jump_strict x ((degree_eq _ _).mp v).2

theorem jump_map (M : Model.{u}) : DegreeMap (M:=M) (fun x => degree (jump x)) := by
  refine ⟨?_,fun x => ⟨jump x,rfl⟩,?_⟩
  · obtain ⟨G,w⟩ := replace (M.power M.omega)
      ((V.root M).ord (V.degree (jumpD (RV.view (V.root M)))))
    refine ⟨G,fun z => (w _).trans ⟨?_,?_⟩⟩
    · rintro ⟨a,m,rfl⟩
      let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
      refine ⟨r,by change M.ordered r.v (degree (jump (view M r.v))) = _; rw [view_eq]⟩
    rintro ⟨x,rfl⟩
    exact ⟨x.v,(M.power_spec _ _).mpr x.sub,by rw [view_eq]⟩
  intro x y e
  obtain ⟨l,m⟩ := (degree_eq _ _).mp e
  exact (degree_eq _ _).mpr ⟨jump_mono l,jump_mono m⟩

theorem dichotomy (ad : AD M) (f : DegreeMap F) (a : OnCone (Above F)) :
    OnCone (fun x => F x = degree x) ∨ OnCone (Raises F) := by
  by_cases q : Cofinal (fun x => F x = degree x)
  · exact Or.inl (cone_of_cofinal ad _ (fun v => (f.1.graph v).eq (V.degree v))
      (fun r s e u => (f.2.2 r s e).symm.trans (u.trans e)) q)
  apply Or.inr
  obtain ⟨b,n⟩ := not_forall.mp q
  obtain ⟨c,h⟩ := a
  refine ⟨join b c,fun x l => ?_⟩
  obtain ⟨y,g,t⟩ := h x ((join_r _ _).trans l)
  exact ⟨y,g,t,fun u => n ⟨x,(join_l _ _).trans l,g.trans ((degree_eq _ _).mpr ⟨u,t⟩)⟩⟩

theorem share_in_interval (a : OnCone (Interval F)) (r : OnCone (RandomBelow F)) :
    OnCone (Shared F) := by
  obtain ⟨b,h⟩ := onCone_inter a r
  refine ⟨b,fun x l => ?_⟩
  obtain ⟨⟨v,s,_,u⟩,y,z,e,t,m⟩ := h x l
  have q := ((degree_eq _ _).mp (e.symm.trans s)).1
  exact ⟨y,z,e,m,(t.trans q).trans u,t⟩

theorem upper_eq (a : OnCone (Interval F)) (j : OnCone (AboveJump F)) :
    OnCone (fun x => F x = degree (jump x)) := by
  obtain ⟨b,h⟩ := onCone_inter a j
  refine ⟨b,fun x l => ?_⟩
  obtain ⟨⟨v,s,_,u⟩,y,e,t⟩ := h x l
  exact s.trans ((degree_eq _ _).mpr
    ⟨u,t.trans ((degree_eq _ _).mp (e.symm.trans s)).1⟩)

theorem shared_nonbase
    (swap : ∀ x r z : Real M, MartinLof x r → MartinLof (join x r) z →
      MartinLof (join x z) r) (s : Shared F x) : Nonbase F x := by
  obtain ⟨y,r,e,m,l,t⟩ := s
  exact ⟨y,r,e,l,t,fun ⟨z,h,k⟩ => random_not_computed (swap x r z m h) k⟩

/-- The program on each side is the very same failed test. -/
theorem nonbase_to_programs {m : Real M} (n : Nonbase F x) (a : Above F x)
    (u : TLe (jump x) (join x m)) :
    ∃ y : Real M, F x = degree y ∧ BothPrograms x y m := by
  obtain ⟨y,d,e,l,t,h⟩ := n
  obtain ⟨v,g,w⟩ := a
  have z : ¬ MartinLof (join x d) m := fun k => h ⟨m,k,l.trans u⟩
  obtain ⟨p,z⟩ := not_forall.mp z
  obtain ⟨W,z⟩ := not_forall.mp z
  obtain ⟨c,b⟩ := Classical.not_imp.mp z
  obtain ⟨k,b⟩ := Classical.not_imp.mp b
  obtain ⟨m',b⟩ := Classical.not_imp.mp b
  have q : TLe x y := w.trans ((degree_eq _ _).mp (g.symm.trans e)).1
  exact ⟨y,e,p,p,W,W,Computes.trans (join_le q t) c,k,
    Computes.trans (join_le (le_jump x) l) c,k,m',fun j =>
    ⟨not_not.mp (fun r => b ⟨j,r⟩),fun _ => id⟩⟩

end FirstJump.Internal
