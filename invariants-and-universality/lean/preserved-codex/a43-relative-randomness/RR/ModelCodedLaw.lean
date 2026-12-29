import RR.ModelPlateau
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Energy
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart Radius Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {P Q : N M → Prop} {a b c d x y z w k n h t : N M} {f g : Fn M}
variable {C U : N M → N M → Prop} {m j₀ l r : N M}

def sectionAt (w i z : N M) := Mask w (cp i z)

theorem sectionD (w : N M) : SeqDef M (sectionAt w) :=
  fun i z => maskD (Num.const _) (i.cp z)

theorem sectionTerm {k : Γ → N M} (v : Num A i) (a : Num A j) (b : Num A k) :
    Num A (fun z => term (sectionAt (i z) (j z)) (k z)) :=
  termD (U:=fun z => sectionAt (i z) (j z))
    (maskD v.up (a.up.cp (Num.norm (V.last _)))) b

theorem sectionEnergy (v : Num A i) (h n : N M) :
    Num A (fun z => energy (sectionAt (i z)) h n) := by
  apply accum_param (Num.const n)
  apply accum_param (Num.const h)
  exact sectionTerm v.up.up (Num.norm (V.last _)).up (Num.norm (V.last _))

theorem sectionScore (v : Num A i) (q : Inside f) (h n : N M) :
    Num A (fun z => score (sectionAt (i z)) h n f) := by
  apply Num.add _ (timesD ((Num.const _).cut (sectionEnergy v h n)) (Num.const _))
  apply accum_param (Num.const n)
  apply accum_param (Num.const h)
  let k := Num.norm (V.last A.up)
  exact timesD (sectionTerm v.up.up (Num.norm (V.last A)).up k) ((FnV.fixed q).call k)

/-- One word holds an internally finite family of (answer,weight)
pairs. The coefficient law includes the residue at the origin. -/
def entries (w : N M) := fun i => lo (look w i)
def weights (w : N M) := fun i => hi (look w i)
def weightSum (w : N M) := accum (weights w) (lo w)
def answerScore (f : Fn M) (d h j w : N M) : Fn M :=
  fun i => score (sectionAt (entries w i)) h (pow d) (mask_value f j 0)
def mixture (f : Fn M) (d h j w : N M) :=
  mix (answerScore f d h j w) (weights w) (lo w)
def denominator (d h w : N M) := times (volume h (pow d)) (weightSum w)

def Responses (U : N M → N M → Prop) (d h r k w : N M) :=
  0 < weightSum w ∧ ∀ i, i < lo w → Answer U (sectionAt (entries w i)) d h r k

theorem entries_in (w : N M) : Inside (entries w) :=
  graph_exists ((Num.const w).look (Num.norm (V.root M))).lo

theorem weights_in (w : N M) : Inside (weights w) :=
  graph_exists ((Num.const w).look (Num.norm (V.root M))).hi

theorem scores_in (v : Inside f) (d h j w : N M) : Inside (answerScore f d h j w) :=
  graph_exists (sectionScore ((FnV.fixed (entries_in w)).call (Num.norm (V.root M)))
    (mask_value_in v _ _) _ _)

theorem for_batch {V : Real M} (v : Inside f) (p : Responses U d h r k w)
    (l₀ : a < l) (e : LowerMixture V j₀ a (mixture f d h j₀ w) (denominator d h w)) :
    Nonempty (BatchLaw U f V d h r k j₀ l) := by
  refine ⟨⟨lo w,fun i => sectionAt (entries w i),entries w,entries_in _,fun _ _ _ _ => Iff.rfl,
    weights w,mask_value f j₀ 0,answerScore f d h j₀ w,0,a,l₀,weights_in _,mask_value_in v _ _,
    scores_in v _ _ _ _,p.1,?_,?_,p.2,fun _ _ => rfl,?_⟩⟩
  · intro i
    unfold mask_value
    split
    · exact refl _
    exact zle _
  · exact fun _ _ h => ite_eq_left h
  rw [stretch_zero]
  exact e

end RR.Internal.Energy
