import IU4101CodedForce
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Internal extraction of a set of ground values from a pair of enumerated
names.  The enumerations themselves may move on every open rectangle. -/
namespace IU4101CodedForce.Ground
open IU4102 IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]

def Cone (P G p r : V) := r ∈ P ∧ Below G r p

def coneF (P G p r : Nat) : IU4102.F :=
  both (.mem r P) (valF G r p)

theorem coneS (s : Nat → V) (P G p r : Nat) :
    sat (coneF P G p r) s ↔ Cone (s P) (s G) (s p) (s r) := by
  simp only [coneF,Cone,Below,andS,valS,sat]

theorem Cone.top {P G p : V} (fp : Frame P G) (hp : p ∈ P) : Cone P G p p :=
  ⟨hp,fp.1 p hp⟩

theorem Cone.trans {P G p r t : V} (pr : Cone P G p r) (rt : Cone P G r t)
    (fp : Frame P G) (hp : p ∈ P) : Cone P G p t :=
  ⟨rt.1, fp.2 t r p rt.1 pr.1 hp rt.2 pr.2⟩

/-- The table gives the child name's value whenever a condition has
settled it. It need not settle any child at the largest condition. -/
def Coherent (P G X : V) : Prop :=
  ∀ x p q b c : V, p ∈ P → Cone P G p q → rel X x b p → rel X x c q → b = c

def Roster (P G K X p d : V) : Prop :=
  p ∈ P ∧
  (∀ x r : V, x ∈ K → Cone P G p r →
    ∃ t b : V, Cone P G r t ∧ b ∈ d ∧ rel X x b t) ∧
  (∀ b r : V, b ∈ d → Cone P G p r →
    ∃ t x : V, Cone P G r t ∧ x ∈ K ∧ rel X x b t)

def rosterF (P G K X p d : Nat) : IU4102.F :=
  both (.mem p P) (both
    (.all (.all (.imp (.mem 1 (K+2)) (.imp (coneF (P+2) (G+2) (p+2) 0)
      (ex (ex (both (coneF (P+4) (G+4) 2 1)
        (both (.mem 0 (d+4)) (relF (X+4) 3 0 1)))))))))
    (.all (.all (.imp (.mem 1 (d+2)) (.imp (coneF (P+2) (G+2) (p+2) 0)
      (ex (ex (both (coneF (P+4) (G+4) 2 1)
        (both (.mem 0 (K+4)) (relF (X+4) 0 3 1))))))))))

theorem rosterS (s : Nat → V) (P G K X p d : Nat) :
    sat (rosterF P G K X p d) s ↔ Roster (s P) (s G) (s K) (s X) (s p) (s d) := by
  simp only [rosterF,Roster,andS,exS,coneS,relS,sat,push]

theorem Roster.down {P G K X p q d : V} (h : Roster P G K X p d)
    (fp : Frame P G) (pq : Cone P G p q) : Roster P G K X q d :=
  ⟨pq.1,fun x r hx qr => h.2.1 x r hx (pq.trans qr fp h.1),
    fun b r hB qr => h.2.2 b r hB (pq.trans qr fp h.1)⟩

theorem Roster.recovers {P G K X p d : V} (h : Roster P G K X p d)
    (fp : Frame P G) (co : Coherent P G X) (b : V) :
    b ∈ d ↔ ∃ x t : V, x ∈ K ∧ Cone P G p t ∧ rel X x b t := by
  constructor
  · intro bd
    obtain ⟨t,x,pt,xk,v⟩ := h.2.2 b p bd (Cone.top fp h.1)
    exact ⟨x,t,xk,pt,v⟩
  · rintro ⟨x,t,xk,pt,v⟩
    obtain ⟨u,c,tu,cd,w⟩ := h.2.1 x t xk pt
    exact (co x t u b c pt.1 tu v w).symm ▸ cd

theorem Roster.only (H : ZF V) {P G K X p q d e : V} (h : Roster P G K X p d)
    (k : Roster P G K X q e) (fp : Frame P G) (co : Coherent P G X)
    (pq : Cone P G p q) : d = e :=
  ext H fun b => ((h.down fp pq).recovers fp co b).trans (k.recovers fp co b).symm

/-- Rectangular dense matching for one direction of the FS jump.
Any two independent strengthenings can be strengthened again together. -/
def Faces (P G Q J K L p q : V) (M : V → V → V → V → Prop) : Prop :=
  ∀ x r s : V, x ∈ K → Cone P G p r → Cone Q J q s →
    ∃ y t u : V, y ∈ L ∧ Cone P G r t ∧ Cone Q J s u ∧ M x y t u

def swap (M : V → V → V → V → Prop) (y x s r : V) : Prop := M x y r s

theorem paired_roster (H : ZF V) {P G Q J K L A X Y p q : V}
    {M : V → V → V → V → Prop}
    (fp : Frame P G) (fq : Frame Q J) (hp : p ∈ P) (hq : q ∈ Q)
    (cx : Coherent P G X) (cy : Coherent Q J Y)
    (left : Faces P G Q J K L p q M) (right : Faces Q J P G L K q p (swap M))
    (step : ∀ x y r s : V, x ∈ K → y ∈ L → Cone P G p r → Cone Q J q s → M x y r s →
      ∃ b : V, b ∈ A ∧ rel X x b r ∧ rel Y y b s) :
    ∃ d : V, sub d A ∧ Roster P G K X p d ∧ Roster Q J L Y q d := by
  obtain ⟨d,hd⟩ := sep H A (fun b => ∃ x t : V, x ∈ K ∧ Cone P G p t ∧ rel X x b t)
    (ex (ex (both (.mem 1 3) (both (coneF 4 5 6 0) (relF 7 1 2 0)))))
    (push K (push P (push G (push p fun _ => X))))
    (by intros; simp only [exS,andS,coneS,relS,sat,push])
  have reach (b s : V) (bd : b ∈ d) (qs : Cone Q J q s) :
      ∃ u y : V, Cone Q J s u ∧ y ∈ L ∧ rel Y y b u := by
    obtain ⟨_,x,r,xk,pr,v⟩ := (hd b).mp bd
    obtain ⟨y,t,u,yl,rt,su,m⟩ := left x r s xk pr qs
    obtain ⟨c,_,xt,yu⟩ := step x y t u xk yl (pr.trans rt fp hp) (qs.trans su fq hq) m
    exact ⟨u,y,su,yl,(cx x r t b c pr.1 rt v xt).symm ▸ yu⟩
  refine ⟨d,fun b bd => ((hd b).mp bd).1,⟨hp,?_,?_⟩,⟨hq,?_,reach⟩⟩
  · intro x r xk pr
    obtain ⟨y,t,u,yl,rt,qu,m⟩ := left x r q xk pr (Cone.top fq hq)
    have pt := pr.trans rt fp hp
    obtain ⟨b,ba,xt,_⟩ := step x y t u xk yl pt qu m
    exact ⟨t,b,rt,(hd b).mpr ⟨ba,x,t,xk,pt,xt⟩,xt⟩
  · intro b r bd pr
    obtain ⟨s,y,qs,yl,v⟩ := reach b q bd (Cone.top fq hq)
    obtain ⟨x,u,t,xk,su,rt,m⟩ := right y s r yl qs pr
    obtain ⟨c,_,xt,yu⟩ := step x y t u xk yl (pr.trans rt fp hp) (qs.trans su fq hq) m
    exact ⟨t,x,rt,xk,(cy y s u b c qs.1 su v yu).symm ▸ xt⟩
  · intro y s yl qs
    obtain ⟨x,u,t,xk,su,pt,m⟩ := right y s p yl qs (Cone.top fp hp)
    obtain ⟨b,ba,xt,yu⟩ := step x y t u xk yl pt (qs.trans su fq hq) m
    exact ⟨u,b,su,(hd b).mpr ⟨ba,x,t,xk,pt,xt⟩,yu⟩

/-- The converse is needed to reflect equality of the decoded invariants. -/
theorem roster_faces {P G Q J K L X Y p q d : V} {M : V → V → V → V → Prop}
    (left : Roster P G K X p d) (right : Roster Q J L Y q d)
    (step : ∀ x y r s b : V, x ∈ K → y ∈ L → b ∈ d →
      rel X x b r → rel Y y b s → M x y r s) :
    Faces P G Q J K L p q M := by
  intro x r s xk pr qs
  obtain ⟨t,b,rt,bd,xt⟩ := left.2.1 x r xk pr
  obtain ⟨u,y,su,yl,yu⟩ := right.2.2 b s bd qs
  exact ⟨y,t,u,yl,rt,su,step x y t u b xk yl bd xt yu⟩

end IU4101CodedForce.Ground
