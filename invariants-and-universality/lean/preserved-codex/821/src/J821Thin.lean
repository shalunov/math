import J821Optimal
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

def Thin (P : Real M → Prop) (k : N M) :=
  ∃ E : Real M, Bound E k ∧ ∀ a, P a → OpenAt E k a
def Cost (P : Real M → Prop) (k : N M) (E : Real M) :=
  Bound E k ∧ ∀ a, P a → OpenAt E k a

variable {P Q : Real M → Prop} {U : Real M} {k : N M}

theorem Thin.sub (t : Thin P k) (d : ∀ x, Q x → P x) : Thin Q k := by
  obtain ⟨E,e,h⟩ := t
  exact ⟨E,e,fun x v => h x (d x v)⟩
theorem large_iff (U : Real M) (k : N M) :
    Large U k ↔ ¬Thin (fun x => ¬OpenAt U 0 x) k := by
  constructor
  · rintro h ⟨E,e,g⟩
    obtain ⟨x,p,q⟩ := h E e
    exact q (g _ p)
  · intro h E e
    apply Classical.byContradiction; intro r
    exact h ⟨E,e,fun x p => not_not.mp (fun q => r ⟨x,p,q⟩)⟩

theorem plus_bound {a b n : N M}
    (u : stretch a (S k) ≤ pow n) (v : stretch b (S k) ≤ pow n) :
    stretch (plus a b) k ≤ pow n := by
  apply cancel_stretch (n:=1)
  rw [← stretch_assoc,show (1:N M) = S 0 from rfl,ps,p0,stretch_add,
    stretch_s (pow _),stretch_zero]
  exact sum_mono u v

theorem Thin.either (t : Thin P (S k)) (r : Thin Q (S k)) :
    Thin (fun a => P a ∨ Q a) k := by
  obtain ⟨E,e,h⟩ := t
  obtain ⟨F,f,g⟩ := r
  let n := Num.norm (V.root M)
  obtain ⟨B,u⟩ := mark_set (fun _ w => Mark E (S k) w ∨ Mark F (S k) w)
    ((markD (RV.const _) (Num.const _) n.hi).or (markD (RV.const _) (Num.const _) n.hi))
  refine ⟨B,(bound_iff _ _).mpr ?_,?_⟩
  · intro m
    apply ll _ (plus_bound ((bound_iff _ _).mp e m) ((bound_iff _ _).mp f m))
    apply stretch_mono
    apply union_count (hit_count _ _ _) (hit_count _ _ _) (hit_count _ _ _)
      (hit_pred _ _ _) (hit_pred _ _ _)
    rintro _ ⟨x,rfl,w,l,a,b⟩
    exact ((u _ _).mp a).imp (fun c => ⟨x,rfl,w,l,c,b⟩) (fun c => ⟨x,rfl,w,l,c,b⟩)
  rintro a (p|q)
  · obtain ⟨w,m,c⟩ := h _ p
    exact ⟨w,(u _ _).mpr (.inl m),c⟩
  obtain ⟨w,m,c⟩ := g _ q
  exact ⟨w,(u _ _).mpr (.inr m),c⟩

theorem costD {F : N M → Real M → Prop} (d : ChoiceDef M F) (a : Num A i) (b : Num A j)
    (c : RV A x) : D A (fun t => Cost (F (i t)) (j t) (x t)) := by
  apply D.and (boundD c b)
  apply allR
  let v := RV.view (V.last A)
  exact (d a.up v).imp (openD c.up b.up v)

theorem thin_sum {F : N M → Real M → Prop} (ad : AD M) (d : ChoiceDef M F)
    (u : ∀ i, Thin (F i) (plus k (S i))) : Thin (fun a => ∃ i, F i a) k := by
  obtain ⟨G,g⟩ := real_choice (P:=fun i => Cost (F i) (plus k (S i))) ad
    (fun a b => costD d a ((Num.const _).add a.s) b) u
  let T := fun i => entry M G i
  let r := fun i => plus k (S i)
  let P := fun (_j : N M) w => ∃ i, Mark (T i) (r i) w
  obtain ⟨B,b⟩ := mark_set P (by
    apply D.exN
    let n := Num.norm (V.last (base M))
    exact markD (entryD (V.const _) n) ((Num.const _).add n.s) (Num.norm (V.root M)).hi.up)
  refine ⟨B,(bound_iff _ _).mpr ?_,?_⟩
  · intro m
    let H := fun i => Hit (T i) (r i) m
    have e : SeqDef M H := fun a c => hitD (entryD (V.const _) a)
      ((Num.const _).add a.s) (Num.const _) c
    apply geom_cover (hit_count _ _ _) (hit_pred _ _ _) e (fun _ _ h => hit_level h)
      (fun i => (bound_iff _ _).mp (g i).1 m)
    rintro _ ⟨x,rfl,w,l,t,c⟩
    obtain ⟨i,v⟩ := (b _ _).mp t
    exact ⟨i,x,rfl,w,l,v,c⟩
  rintro x ⟨i,p⟩
  obtain ⟨w,t,c⟩ := (g i).2 _ p
  exact ⟨w,(b _ _).mpr ⟨i,t⟩,c⟩

theorem approximate_thin (opt : Optimal P k U) {W : Real M} (w : P W)
    (d : Under W U 0 0) :
    Thin (fun a => OpenAt U 0 a ∧ ¬OpenAt W 0 a) k := by
  obtain ⟨_,E,e,g⟩ := approximate opt w d
  exact ⟨E,e,fun a ⟨p,q⟩ => (g _ p).resolve_left (fun h => q (stage_open _ h))⟩
end IU821FO
