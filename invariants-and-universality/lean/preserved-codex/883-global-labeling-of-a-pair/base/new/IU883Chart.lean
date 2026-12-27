import IU622KU
import IU882Diagonal
import IU882Transport
open IU16410 IU823FO IU622F IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
universe u
namespace IU883
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l r : Γ → N M} {f g : Γ → M.obj}

/-- The one-coordinate chart of the internal binary product game. -/
def single (x : Real M) := M.singleton (M.ordered M.empty (cantor x))
theorem sing_v {x : Γ → Real M} (d : RV A x) : V A (fun a => single (x a)) :=
  (V.ord (V.const _) d.bit.graph).pair (V.ord (V.const _) d.bit.graph)

theorem zero_of_one {n : N M} (h : n < 1) : n = 0 := anti (ltS.mp h) (zle _)

theorem sing_mem (x : Real M) (z : M.obj) :
    M.mem z (single x) ↔ z = M.ordered M.empty (cantor x) :=
  (M.pair_spec _ _ _).trans (iff_of_eq (or_self _))

theorem sing_read (x : Real M) : read M (single x) M.empty = cantor x :=
  pick_spec (p:=M.atPair (single x) M.empty) ((sing_mem x _).mpr rfl)
    fun _ e => (op_inj ((sing_mem x _).mp e)).2

theorem sing_map {B : M.obj} (hc : CantorDomain M B) (x : Real M) :
    (native M).Map (single x) M.one B := by
  constructor
  · intro z hz
    refine ⟨M.empty,next (0 : N M),?_⟩
    change z = M.ordered M.empty (read M (single x) M.empty)
    rw [sing_read]; exact (sing_mem x _).mp hz
  · intro z hz
    have e : z = M.empty :=
      congrArg N.v (zero_of_one (n:=⟨z,IU622.nat_sub (zf M) _ (1 : N M).ok z hz⟩) hz)
    subst z
    change M.mem (read M (single x) M.empty) B ∧ M.mem (M.ordered M.empty (read M (single x) M.empty)) (single x)
    rw [sing_read]
    exact ⟨(hc _).mpr (cantor_ok _),(sing_mem x _).mpr rfl⟩

theorem space (M : Model.{u}) : ∃ B, CantorDomain M B := by
  obtain ⟨B,e⟩ := real_range cantor (RV.view (V.root M)).bit.graph
  refine ⟨B,fun z => (e z).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,rfl⟩; exact cantor_ok x
  · exact fun h => ⟨_,(cantor_real h).symm⟩

/-- Definability here is with arbitrary internal set parameters. In particular
every internal binary event qualifies by membership in its own graph. -/
def Relation (P : Real M → Real M → Prop) :=
  ∀ {Δ : Type u} {B : Ctx M Δ} {x y : Δ → Real M},
    RV B x → RV B y → D B (fun t => P (x t) (y t))

def node (x y : Real M) := M.ordered M.empty (M.ordered (single x) (cantor y))

theorem allnodes (M : Model.{u}) :
    ∃ T, ∀ x y : Real M, M.mem (node x y) T := by
  obtain ⟨T,e⟩ := real_range (M:=M) (fun x => node (evenPart x) (oddPart x)) (by
    apply V.ord (V.const _)
    apply V.ord
    · apply sing_v
      apply FnV.tape
      unfold FnV ev
      apply FnV.call (RV.view (V.root M)).bit.up
      fd
    · apply FnV.graph
      apply RV.bit
      apply FnV.tape
      unfold FnV ev
      apply FnV.call (RV.view (V.root M)).bit.up
      fd)
  refine ⟨T,fun x y => (e _).mpr ⟨join x y,?_⟩⟩
  have h := Computes.self (bitIn (join x y))
  have idn := Computes.ident (o:=bit (join x y))
  have a : evenPart (join x y) = x := by
    apply Real.by_bit; intro i
    unfold evenPart ev
    rw [(h.ap (idn.add idn)).1.bit_tape,bit_bool]; exact (join_spec x y i).1
  have b : oddPart (join x y) = y := by
    apply Real.by_bit; intro i
    unfold oddPart ev
    rw [(h.ap (idn.add idn).succ).1.bit_tape,bit_bool]; exact (join_spec x y i).2
  rw [a,b]

theorem chart_set {P : Real M → Real M → Prop} (d : Relation P) :
    ∃ G, ∀ p q, fiber M G M.empty p q ↔
      ∃ x y : Real M, p = single x ∧ q = cantor y ∧ P x y := by
  obtain ⟨T,t⟩ := allnodes M
  let R := fun z => ∃ x y : Real M, z = node x y ∧ P x y
  have r : D (base M) R := by
    apply D.exR
    apply D.exR
    have x := RV.view (V.last (base M)).up
    have y := RV.view (V.last (base M).up)
    exact ((V.root _).up.up.eq ((V.const _).ord ((sing_v x).ord y.bit.graph))).and (d x y)
  obtain ⟨G,g⟩ := sep T r
  refine ⟨G,fun p q => ?_⟩
  constructor
  · intro h
    obtain ⟨_,x,y,e,a⟩ := (g _).mp h
    obtain ⟨l,k⟩ := op_inj (op_inj e).2
    exact ⟨x,y,l,k,a⟩
  · rintro ⟨x,y,rfl,rfl,h⟩
    exact (g _).mpr ⟨t _ _,x,y,rfl,h⟩


theorem rect_iff (x y : Real M) (w : N M) :
    Rect M 1 (single x) (cantor y) w ↔ Cylinder (look w 0) x ∧ Cylinder (look w 1) y := by
  unfold Rect Fits Cylinder
  rw [(cantor_graph y).fun_eq]
  constructor
  · intro h
    have e := h.1 0 (next 0)
    change ∀ k, k < lo (look w 0) → val M (read M (single x) M.empty) k = _ at e
    rw [sing_read,(cantor_graph x).fun_eq] at e
    exact ⟨e,h.2⟩
  · intro h
    refine ⟨fun i hi => ?_,h.2⟩
    obtain rfl := zero_of_one hi
    change ∀ k, k < lo (look w 0) → val M (read M (single x) M.empty) k = _
    rw [sing_read,(cantor_graph x).fun_eq]
    exact h.1

def Hit (a x y : Real M) :=
  ∀ j, ∃ w, Signal a j w ∧ Cylinder (look w 0) x ∧ Cylinder (look w 1) y

theorem chart_spec {P : Real M → Real M → Prop} {G : M.obj}
    (e : ∀ p q, fiber M G M.empty p q ↔
      ∃ x y : Real M, p = single x ∧ q = cantor y ∧ P x y) (x y : Real M) :
    fiber M G M.empty (single x) (cantor y) ↔ P x y := by
  refine (e _ _).trans ⟨?_,fun h => ⟨x,y,rfl,rfl,h⟩⟩
  rintro ⟨u,v,m,n,h⟩
  have k := congrArg (fun z => read M z M.empty) m
  change read M (single x) M.empty = read M (single u) M.empty at k
  rw [sing_read,sing_read] at k
  have a := congrArg (realOf M) k
  have b := congrArg (realOf M) n
  rw [real_cantor,real_cantor] at a b
  rwa [a,b]

/-- A genuine same-model category alternative for each binary internal event. -/
theorem dichotomy (ad : AD M) {P : Real M → Real M → Prop} (d : Relation P) :
    ∃ (a : Real M) (v : N M) (p : Prop), DenseAt 1 a ∧
      ∀ x y, Cylinder (look v 0) x → Cylinder (look v 1) y → Hit a x y → (P x y ↔ p) := by
  obtain ⟨B,hc⟩ := space M
  obtain ⟨G,e⟩ := chart_set d
  rcases category_case ad hc G M.empty 1 with ⟨a,d',s⟩ | ⟨v,a,d',s⟩
  · refine ⟨a,0,False,d',fun x y _ _ hit => iff_false_intro (fun h => ?_)⟩
    obtain ⟨j,g⟩ := s (single x) (cantor y) (sing_map hc _) ((hc _).mpr (cantor_ok _))
      ((chart_spec e x y).mpr h)
    obtain ⟨w,u,k⟩ := hit j
    exact g w u ((rect_iff _ _ _).mpr k)
  · refine ⟨a,v,True,d',fun x y i j hit => iff_true_intro ((chart_spec e x y).mp ?_)⟩
    apply s _ _ ⟨sing_map hc _,(hc _).mpr (cantor_ok _)⟩ ((rect_iff _ _ _).mpr ⟨i,j⟩)
    intro k
    obtain ⟨w,g,l⟩ := hit k
    exact ⟨w,g,(rect_iff _ _ _).mpr l⟩

theorem map_native {X Y F : M.obj} (h : Maps M X Y F) : (native M).Map F X Y :=
  ⟨fun _ e => (h.1 _).mp e,fun x hx => ⟨h.2 _ hx,(h.1 _).mpr ⟨x,hx,rfl⟩⟩⟩

def index (x : Real M) (v : M.obj) :=
  IU622F.least (fun i => Gives x (realOf M v) i)

theorem index_v (x : Real M) : V (base M) (fun v => (index x v).v) := by
  apply Num.v
  apply numLeast (p:=fun v i => Gives x (realOf M v) i)
  exact dGives (RV.const _) (FnV.rd (V.root M).up).tape (Num.norm (V.last _))

theorem index_spec {x y : Real M} (h : TLe y x) : Gives x y (index x (cantor y)) := by
  unfold index
  rw [real_cantor]
  exact (least_spec (P:=fun i => Gives x y i)
    (dGives (RV.const _) (RV.const _) (Num.norm (V.root M))) (codes_cover h)).1

theorem lower_countable (x : Real M) :
    ∃ B, (native M).AtMost B M.omega ∧ ∀ y : Real M, TLe y x → M.mem (cantor y) B := by
  obtain ⟨C',hc⟩ := space M
  obtain ⟨B,b⟩ := sep C' (D.TLe (FnV.rd (V.root M)).tape (RV.const x))
  obtain ⟨F,m,e⟩ := realize B M.omega _ (index_v x) (fun z _ => (index x z).ok)
  refine ⟨B,⟨F,map_native m,?_⟩,?_⟩
  · intro u v hu hv h
    change read M F u = read M F v at h
    rw [e u hu,e v hv] at h
    obtain ⟨a,s⟩ := (b u).mp hu
    obtain ⟨c,t⟩ := (b v).mp hv
    obtain ⟨y,rfl⟩ := (graph_code hc u).mp a
    obtain ⟨z,rfl⟩ := (graph_code hc v).mp c
    change TLe (realOf M (cantor y)) x at s
    change TLe (realOf M (cantor z)) x at t
    rw [real_cantor] at s t
    have g := index_spec s
    rw [N.ext h] at g
    exact congrArg cantor (gives_unique g (index_spec t))
  · intro y h
    refine (b _).mpr ⟨(hc _).mpr (cantor_ok y),?_⟩
    change TLe (realOf M (cantor y)) x
    rwa [real_cantor]

/-- An internal dense sequence excluding every lower-cone pair. -/
theorem avoid (ad : AD M) : ∃ a : Real M, DenseAt 1 a ∧
    ∀ x y : Real M, Hit a x y → ¬ TLe y x := by
  obtain ⟨B,hc⟩ := space M
  obtain ⟨G,e⟩ := chart_set (P:=fun x y : Real M => TLe y x) (fun i j => D.TLe j i)
  rcases category_case ad hc G M.empty 1 with ⟨a,d,s⟩|h
  · refine ⟨a,d,fun x y hit t => ?_⟩
    obtain ⟨j,g⟩ := s _ _ (sing_map hc x) ((hc _).mpr (cantor_ok y))
      ((chart_spec e x y).mpr t)
    obtain ⟨w,k,r⟩ := hit j
    exact g w k ((rect_iff _ _ _).mpr r)
  · apply False.elim
    apply large_not_countable hc h
    intro p _
    obtain ⟨D',l,r⟩ := lower_countable (realOf M (read M p M.empty))
    refine ⟨D',l,fun q t => ?_⟩
    obtain ⟨x,y,rfl,rfl,k⟩ := (e p q).mp t
    rw [sing_read,real_cantor] at r
    exact r y k

end IU883
