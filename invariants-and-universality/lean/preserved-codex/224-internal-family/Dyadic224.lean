import Common224
import IU863Sem
open IU16410 IU823FO
noncomputable section
namespace IU224
universe u
open Classical
set_option maxHeartbeats 900000
set_option maxRecDepth 2500
variable {M : Model.{u}}

open IU863

class Dyadic (M : Model.{u}) : Prop where
  rules : ∃ view : M.obj → Real M, (∀ {Γ : Type u} {A : Ctx M Γ} {f : Γ → M.obj},
      V A f → V A (fun a => (view (f a)).v)) ∧
    ∀ {Γ : Type u} {A : Ctx M Γ} {P : Γ → Real M → Prop},
      D A.up (fun z => P z.1 (view z.2)) → D A (fun a => AE (P a))

def Cross (M : Model.{u}) (I J : M.obj) :=
  let L := M.sUnion (M.pair I J)
  onSet M (M.power (M.power L)) fun z => ∃ i j, M.mem i I ∧ M.mem j J ∧ z = M.ordered i j

def Layout (M : Model.{u}) (I e : M.obj) :=
  Maps M (Cross M I M.omega) M.omega e ∧ ∀ x y,
    M.mem x (Cross M I M.omega) → M.mem y (Cross M I M.omega) → read M e x = read M e y → x = y

def strip (M : Model.{u}) (e x i : M.obj) :=
  onSet M M.omega fun n => M.mem (read M e (M.ordered i n)) x

def rows (M : Model.{u}) (I e x : M.obj) := graph M I (strip M e x)

def rawSpace (M : Model.{u}) (I : M.obj) := space M I (M.power M.omega)

def conull (M : Model.{u}) (I e : M.obj) :=
  onSet M (M.power (rawSpace M I)) fun E => AE fun r : Real M => M.mem (rows M I e r.v) E

variable [Logic M] {Γ : Type u} {A : Ctx M Γ} {I e i : M.obj}

theorem cross_mem (I J i j : M.obj) :
    M.atPair (Cross M I J) i j ↔ M.mem i I ∧ M.mem j J := by
  unfold Sets.atPair Cross
  rw [on_iff _ (p:=fun z => ∃ a b, M.mem a I ∧ M.mem b J ∧ z = M.ordered a b) (by code224)]
  constructor
  · rintro ⟨_,a,b,h,k,d⟩; rwa [(Logic.op d).1,(Logic.op d).2,and_iff_right h]
  rintro ⟨h,k⟩
  refine ⟨(M.power_spec _ _).mpr ?_,i,j,h,k,rfl⟩
  let L := M.sUnion (M.pair I J)
  have a : M.mem i L := (M.union_spec _ _).mpr ⟨I,(M.pair_spec _ _ _).mpr (.inl rfl),h⟩
  have b : M.mem j L := (M.union_spec _ _).mpr ⟨J,(M.pair_spec _ _ _).mpr (.inr rfl),k⟩
  intro y hy; apply (M.power_spec _ _).mpr; intro x hx
  rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;>
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;> assumption

theorem stripV (e : M.obj) {x i : Γ → M.obj} (hx : V A x) (hi : V A i) :
    V A (fun a => strip M e (x a) (i a)) := by unfold strip; apply setV; code224

theorem rowsV (I e : M.obj) {x : Γ → M.obj} (hx : V A x) :
    V A (fun a => rows M I e (x a)) := by unfold rows; apply graphV; apply stripV <;> code224

theorem strip_mem (e x i n : M.obj) : M.mem n (strip M e x i) ↔
    M.mem n M.omega ∧ M.mem (read M e (M.ordered i n)) x :=
  on_iff _ (p:=fun n => M.mem (read M e (M.ordered i n)) x) (by code224) n

theorem rows_maps (I e x : M.obj) : Maps M I (M.power M.omega) (rows M I e x) := by
  have v := stripV e (Logic.fixed x) Logic.root
  unfold rows
  constructor
  · intro i hi; rw [lookup v hi]
    exact (M.power_spec _ _).mpr fun n hn => ((strip_mem _ _ _ _).mp hn).1
  intro z; rw [graph_iff _ v]
  exact ⟨fun ⟨i,h,a⟩ => ⟨i,h,by rw [lookup v h,a]⟩,
    fun ⟨i,h,a⟩ => ⟨i,h,by rwa [lookup v h] at a⟩⟩

theorem row_bit (l : Layout M I e) (x : Real M) (hi : M.mem i I) (n : N M) :
    M.mem n.v (read M (rows M I e x.v) i) ↔
      M.mem (show N M from ⟨_,l.1.1 _ ((cross_mem _ _ _ _).mpr ⟨hi,n.ok⟩)⟩).v x.v := by
  rw [rows,lookup (stripV e (Logic.fixed x.v) Logic.root) hi,strip_mem,and_iff_right n.ok]

theorem conull_mem [Dyadic M] {E : M.obj} (sub : M.sub E (rawSpace M I)) (e : M.obj) :
    M.mem E (conull M I e) ↔ AE (fun x : Real M => M.mem (rows M I e x.v) E) := by
  obtain ⟨_,v,d⟩ := Dyadic.rules (M:=M)
  rw [conull,on_iff _ (d (P:=fun B x => M.mem (rows M I e x.v) B)
    (Logic.mem (rowsV _ _ (v (Logic.last _))) (Logic.lift Logic.root))),
    and_iff_right ((M.power_spec _ _).mpr sub)]

theorem common_probe [Dyadic M] [Moves M] (ad : AD M) {T U : M.obj} (u : UF M T U)
    (J G a f d : M.obj) (_l : Layout M I e)
    (hd : ∀ s, Query M I J s → ∃ n : N M, read M d n.v = s) :
    ∃ C, M.mem C U ∧ ∀ t v, M.mem t C → M.mem v C → ∀ s, Query M I J s →
      (AE (fun r : Real M => Hit M (draw M I a (rows M I e r.v))
        (out M I G a f t (rows M I e r.v)) s M.empty) ↔
       AE (fun r : Real M => Hit M (draw M I a (rows M I e r.v))
        (out M I G a f v (rows M I e r.v)) s M.empty)) := by
  obtain ⟨C,c,w⟩ := queries ad u I J G a f (conull M I e) d hd
  refine ⟨C,c,fun t v ht hv s hs => ?_⟩
  have eq (x) : M.mem (probe M I G a f x s M.empty) (conull M I e) ↔
      AE (fun r : Real M => Hit M (draw M I a (rows M I e r.v))
        (out M I G a f x (rows M I e r.v)) s M.empty) := by
    rw [conull_mem (I:=I) (fun r hr => (maps_iff _ _ _).mpr ((probe_mem _ _ _ _ _ _ _ _).mp hr).1)]
    simp only [probe_mem,rows_maps,true_and]
  exact (eq t).symm.trans (((w t ht s hs).trans (w v hv s hs).symm).trans (eq v))

end IU224
