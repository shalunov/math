import YuMerge

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

variable {F G : N M → Real M → Real M} {f g : Real M → Real M} {k : N M}
variable {R : N M → Real M → Real M → Prop}

variable {P₀ : Real M → Real M → Prop}

def InnerPair (R : N M → Real M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {r s : Γ → Real M},
    Num A i → RV A r → RV A s → D A (fun z => R (i z) (r z) (s z))

def Certificate (P : Real M → Real M → Prop) (k : N M) (z : Real M) :=
  Brackets P k (unpack (rowReal z 0)) (unpack (rowReal z 1))

theorem certD {r : Γ → Real M} (d : InnerPair R) (n : Num A i) (k : Num A j) (z : RV A r) :
    D A (fun v => Certificate (R (i v)) (j v) (r v)) := by
  apply D.allR
  let x := RV.view (V.last A)
  let f := unpackD (rowRealD z.up (Num.const 0)) x
  let g := unpackD (rowRealD z.up (Num.const 1)) x
  apply D.and (bandD f g k.up)
  apply D.allR
  let y := RV.view (V.last A.up)
  let p := d n.up.up x.up y
  exact (p.imp (openD f.up (Num.const _) y)).and (p.neg.imp (openD g.up (Num.const _) y))

theorem cert_iff (dc : DC M) :
    (∃ z, Certificate P₀ k z) ↔ ∃ f g, RealMap f ∧ RealMap g ∧ Brackets P₀ k f g := by
  refine ⟨fun ⟨z,t⟩ => ⟨_,_,unpack_map dc _,unpack_map dc _,t⟩,?_⟩
  rintro ⟨f,g,u,v,h⟩
  obtain ⟨a,a'⟩ := represents_map dc u
  obtain ⟨b,b'⟩ := represents_map dc v
  let F := fun i : N M => if i = 0 then a else b
  have e : ListIn F := by
    intro Γ A i n
    unfold RV F
    simp only [apply_ite Real.v]
    exact V.ite (n.eq (Num.const 0)) (V.const _) (V.const _)
  obtain ⟨z,w⟩ := pack_real e
  refine ⟨z,?_⟩
  unfold Certificate
  simpa only [w,F,ite_true,ite_eq_right nz,a',b'] using h

theorem regularD (dc : DC M) (d : InnerPair R) (n : Num A i) :
    D A (fun z => Regular (R (i z))) := by
  have t : D A (fun z => ∀ k, ∃ r, Certificate (R (i z)) k r) := by
    apply D.allN
    apply D.exR
    exact certD d n.up.up (Num.norm (V.last A)).up (RV.view (V.last A.up))
  exact t.congr fun _ => forall_congr' fun _ => cert_iff dc

theorem collect (dc : DC M) (d : InnerPair R) (b : ∀ i, Regular (R i))
    (p : N M → N M) (q : Inside p) :
    ∃ F G, Fields F ∧ (∀ i, RealMap (F i)) ∧ Fields G ∧ (∀ i, RealMap (G i)) ∧
      ∀ i, Brackets (R i) (p i) (F i) (G i) := by
  have a : ChoiceDef M (fun i z => Certificate (R i) (p i) z) :=
    fun n r => certD d n ((FnV.fixed q).call n) r
  obtain ⟨H,h⟩ := selectReal (dc_choice dc) a (fun i => (cert_iff dc).mpr (b i (p i)))
  let F := fun j i => unpack (rowReal (entry M H i) j)
  have u (j) : Fields (F j) :=
    fun n r => unpackD (rowRealD (entryD (V.const _) n) (Num.const _)) r
  exact ⟨F 0,F 1,u _,fun _ => unpack_map dc _,u _,fun _ => unpack_map dc _,h⟩

theorem regular_union (dc : DC M) (d : InnerPair R) (b : ∀ i, Regular (R i)) :
    Regular (fun x y => ∃ i, R i x y) := by
  intro k
  obtain ⟨_,_,a,u,c,v,h⟩ := collect dc d b (fun i => plus (S k) (S i))
    (graph_exists ((Num.const _).add (Num.norm (V.root M)).s))
  exact merge dc a u c v h

theorem Regular.negate (h : Regular P₀) : Regular (fun x y => ¬ P₀ x y) := by
  intro k
  obtain ⟨f,g,a,b,c⟩ := h k
  exact ⟨g,f,b,a,fun x => ⟨(c x).1.flip,fun y => ⟨((c x).2 y).2,
    fun p => ((c x).2 y).1 (not_not.mp p)⟩⟩⟩

theorem Regular.rewrite {Q₀ : Real M → Real M → Prop} (h : Regular P₀)
    (e : ∀ x y, Q₀ x y ↔ P₀ x y) : Regular Q₀ :=
  (show P₀ = Q₀ from funext fun x => funext fun y => propext (e x y).symm) ▸ h

end IU8114.Transport
