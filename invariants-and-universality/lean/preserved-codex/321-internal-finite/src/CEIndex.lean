import CEOrder
open IU16410 IU823FO Classical
noncomputable section
namespace CE321
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {f g h k l : Γ → M.obj} {a b c x y z : M.obj}
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def constGraph (M : Model.{u}) (a b : M.obj) := graph M a (fun _ => b)
theorem read_const (h : M.mem x a) (b : M.obj) : read M (constGraph M a b) x = b :=
  read_graph (V.const _) h
theorem family_prod (a b : M.obj) :
    family M a (constGraph M a b) = prod M a b := by
  apply M.ext; intro z; rw [in_family,mem_prod]
  exact exists_congr fun i => exists_congr fun j => and_congr_right fun h =>
    by rw [read_const h]
def productOrder (M : Model.{u}) (a b r s : M.obj) :=
  lex M (prod M a b) r (constGraph M a s)
theorem productWell {r s : M.obj} (p : Well M a r) (q : Well M b s) :
    Well M (prod M a b) (productOrder M a b r s) := by
  have u (i) (h : M.mem i a) : Well M (read M (constGraph M a b) i)
      (read M (constGraph M a s) i) := by rw [read_const h,read_const h]; exact q
  have e := lexWell p u
  rwa [family_prod] at e

def patternOrder (M : Model.{u}) (n m : M.obj) :=
  powerOrder M (prod M (M.power n) (M.power m))
    (productOrder M (M.power n) (M.power m)
      (powerOrder M n (elemOrder M n)) (powerOrder M m (elemOrder M m)))
theorem patternWell (n m : N M) :
    Well M (patterns M n.v m.v) (patternOrder M n.v m.v) :=
  (productWell ((natWell n).power (nsmall n)) ((natWell m).power (nsmall m))).power
    ((nsmall n).power.product (nsmall m).power)

theorem delem (p : V A f) : V A (fun x => elemOrder M (f x)) := by unfold elemOrder rel; pf
theorem dpoword (p : V A f) (q : V A g) : V A (fun x => powerOrder M (f x) (g x)) := by
  unfold powerOrder rel diffAt; pf
theorem dprord (p : V A f) (q : V A g) (s : V A h) (t : V A k) :
    V A (fun x => productOrder M (f x) (g x) (h x) (k x)) := by
  unfold productOrder lex rel constGraph; pf
theorem dpatord (p : V A f) (q : V A g) :
    V A (fun x => patternOrder M (f x) (g x)) := by
  unfold patternOrder
  repeat' first | pstep | with_reducible apply delem | with_reducible apply dpoword | with_reducible apply dprord

def banks (M : Model.{u}) (T u : M.obj) :=
  graph M (prod M T T) fun z => patterns M (ar M u (fst M z)).v (ar M u (snd M z)).v
def orders (M : Model.{u}) (T u : M.obj) :=
  graph M (prod M T T) fun z => patternOrder M (ar M u (fst M z)).v (ar M u (snd M z)).v
def ids (M : Model.{u}) (T u : M.obj) := family M (prod M T T) (banks M T u)
def ordering (M : Model.{u}) (T u r : M.obj) :=
  lex M (ids M T u) (productOrder M T T r r) (orders M T u)
def address (M : Model.{u}) (i j R : M.obj) := M.ordered (M.ordered i j) R
def xs (M : Model.{u}) (T u : M.obj) :=
  graph M (ids M T u) fun a =>
    slots M (ar M u (fst M (fst M a))).v (ar M u (snd M (fst M a))).v (snd M a)
def ts (M : Model.{u}) (T u c : M.obj) :=
  graph M (ids M T u) fun a =>
    read M (read M (read M c (fst M (fst M a))) (snd M (fst M a))) (snd M a)

variable {T u r i j R : M.obj}
theorem bank_at (h : M.mem x (prod M T T)) :
    read M (banks M T u) x = patterns M (ar M u (fst M x)).v (ar M u (snd M x)).v := by
  unfold banks; apply read_graph _ h; unfold patterns ar; pf
theorem order_at (h : M.mem x (prod M T T)) :
    read M (orders M T u) x = patternOrder M (ar M u (fst M x)).v (ar M u (snd M x)).v := by
  unfold orders; apply read_graph _ h; apply dpatord <;> unfold ar <;> pf

theorem well_indexed (p : Well M T r) (u : M.obj) :
    Well M (ids M T u) (ordering M T u r) := by
  apply lexWell (productWell p p)
  intro x hx; rw [bank_at hx,order_at hx]; exact patternWell _ _
theorem id_at (hi : M.mem i T) (hj : M.mem j T)
    (h : M.mem R (patterns M (ar M u i).v (ar M u j).v)) :
    M.mem (address M i j R) (ids M T u) := by
  have p := (at_prod T T i j).mpr ⟨hi,hj⟩
  exact (in_family _ _ _).mpr ⟨_,R,p,by rwa [bank_at p,fst_ord,snd_ord],rfl⟩
theorem split_id (h : M.mem x (ids M T u)) :
    ∃ i j R, M.mem i T ∧ M.mem j T ∧ M.mem R (patterns M (ar M u i).v (ar M u j).v) ∧
      x = address M i j R := by
  obtain ⟨p,R,hp,hR,rfl⟩ := (in_family _ _ _).mp h
  obtain ⟨i,j,hi,hj,rfl⟩ := (mem_prod _ _ _).mp hp
  rw [bank_at hp,fst_ord,snd_ord] at hR
  exact ⟨i,j,R,hi,hj,hR,rfl⟩
theorem xs_at (h : M.mem (address M i j R) (ids M T u)) :
    read M (xs M T u) (address M i j R) = slots M (ar M u i).v (ar M u j).v R := by
  rw [xs,read_graph (by unfold ar; pf) h]; simp only [address,fst_ord,snd_ord]
theorem ts_at (h : M.mem (address M i j R) (ids M T u)) (c t : M.obj) :
    read M (read M (ts M T u c) (address M i j R)) t = observe M c i j R t := by
  rw [ts,read_graph (by pf) h]; simp only [address,fst_ord,snd_ord,observe]

def Binary (M : Model.{u}) (I d c : M.obj) :=
  ∀ i, M.mem i I → Small M (read M d i) ∧
    ∀ t, Tuple M (read M d i) t →
      read M (read M c i) t = M.empty ∨ read M (read M c i) t = M.one
def UniformBinary (M : Model.{u}) (I d c e : M.obj) :=
  ∀ i, M.mem i I →
    let D := read M d i
    ∀ t t', Tuple M D t → Tuple M D t' → Distinct M D t → Distinct M D t' →
      shape M D t = shape M D t' →
      read M (read M c i) (liftTuple M e D t) = read M (read M c i) (liftTuple M e D t')

theorem binaryIndex (T u F : M.obj) :
    Binary M (ids M T u) (xs M T u) (ts M T u (colors M T u F)) := by
  intro x hx
  obtain ⟨i,j,R,hi,hj,hR,rfl⟩ := split_id hx
  rw [xs_at hx]
  refine ⟨slot_small _ _ _,fun t ht => ?_⟩
  rw [ts_at hx]
  exact two_colors T u F _ _ hi hj R hR t ht

theorem passIndex {c e : M.obj}
    (p : UniformBinary M (ids M T u) (xs M T u) (ts M T u c) e) :
    ConstantOnShapes M T u c e := by
  intro i j hi hj R hR
  have h := id_at hi hj hR
  have a := p _ h
  rw [xs_at h] at a
  intro D t t' l m n k s
  rw [← ts_at h,← ts_at h]
  exact a t t' l m n k s

end CE321
