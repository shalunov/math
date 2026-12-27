import IU8111Upper
import J821Thin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU824Pick
open Classical
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {x y : Γ → Real M}

def price (k w : N M) := plus k (S w)

def contains (F : N M → Real M → Prop) (w : N M) (u : Real M) :=
  ∀ x, F w x → OpenAt u 0 x

theorem containsD {F : N M → Real M → Prop} (d : ChoiceDef M F) :
    ChoiceDef M (contains F) := by
  intro Γ A i x n a
  apply allR
  let b := RV.view (V.last A)
  exact (d n.up b).imp (openD a.up (Num.const 0) b)

theorem covers (ac : SequenceChoice M) {F : N M → Real M → Prop} (d : ChoiceDef M F)
    (k : N M) :
    ∃ G : M.obj, ∀ w, Optimal (contains F w) (price k w) (entry M G w) := by
  have a : ChoiceDef M (contains F) := containsD d
  obtain ⟨U,u⟩ := solo_open (M:=M) (P:=fun _ => True)
    (fun v => (v.v.eq v.v).congr (fun _ => iff_true_intro rfl))
    (fun _ _ => ⟨0,fun _ _ => trivial⟩)
  exact selectReal ac (P:=fun w => Optimal (contains F w) (price k w))
    (fun n t => optimalD a n ((Num.const _).add n.s) t)
    (fun w => optimal (P:=contains F w) (fun v => a (Num.const w) v)
      ⟨U,fun x _ => (u x).mpr trivial⟩ _)

/-- Collect the discounted exceptional opens using a sequence in the model. -/
theorem collect (ac : SequenceChoice M) {F : N M → Real M → Prop} (d : ChoiceDef M F)
    {k : N M} (v : ∀ w, Thin (F w) (price k w)) :
    ∃ E : Real M, Bound E k ∧ ∀ w a, F w a → OpenAt E k a := by
  obtain ⟨G,g⟩ := selectReal ac (P:=fun w => Cost (F w) (price k w))
    (fun n b => costD d n ((Num.const k).add n.s) b) v
  let marked := fun w => ∃ i, Mark (entry M G i) (price k i) w
  obtain ⟨E,e⟩ := mark_set (M:=M) (fun _ => marked) (by
    apply D.exN
    let n := Num.norm (V.last (base M))
    exact markD (entryD (V.const G) n) ((Num.const k).add n.s) (Num.norm (V.root M)).hi.up)
  refine ⟨E,(bound_iff E k).mpr ?_,?_⟩
  · intro n
    let H := fun w => Hit (entry M G w) (price k w) n
    have t : SeqDef M H := fun i j => hitD (entryD (V.const G) i)
      ((Num.const k).add i.s) (Num.const n) j
    apply geom_cover (hit_count E k n) (hit_pred E k n) t (fun _ _ v => hit_level v)
      (fun w => (bound_iff _ _).mp (g w).1 n)
    rintro _ ⟨a,rfl,u,p,b,z⟩
    obtain ⟨w,t'⟩ := (e _ _).mp b
    exact ⟨w,a,rfl,u,p,t',z⟩
  intro w a u
  obtain ⟨i,m,h⟩ := (g w).2 a u
  exact ⟨i,(e _ _).mpr ⟨w,m⟩,h⟩
end IU824Pick
