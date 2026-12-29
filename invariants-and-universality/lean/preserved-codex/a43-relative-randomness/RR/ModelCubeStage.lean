import RR.ModelCubeCompact
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Cubical
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500

variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {m n x y z w a b c h d l r s t p q : N M} {P Q : N M → Prop}
variable {F G : N M → N M → Prop} {f g : Fn M}


open Rounding
variable {u₀ v₀ k₀ i₀ : N M}

def stageMap (f : Fn M) (n x : N M) := f (cp n x)
def stepSize (n : N M) := times (pow n) n
def places (n : N M) := pow (stepSize n)
def value (f : Fn M) (n z i : N M) :=
  accum (fun t => stageMap f n (cp (look z t) i)) (places n)

def Stage (f : Fn M) (n z : N M) :=
  Barycenter (stageMap f n) (look z) n (pow n) (stepSize n)

def totalBox (f : Fn M) := ∀ n, MapsBox (stageMap f n) n (pow n)

theorem stepSizeD (a : Num A i) : Num A (fun z => stepSize (i z)) :=
  timesD (stretchD (Num.const _) a) a

theorem placesD (a : Num A i) : Num A (fun z => places (i z)) :=
  stretchD (Num.const _) (stepSizeD a)

theorem valueD (v : Inside f) (a : Num A i) (b : Num A j) (c : Num A k) :
    Num A (fun z => value f (i z) (j z) (k z)) :=
  accum_param (b:=fun z t => stageMap f (i z) (cp (look (j z) t) (k z))) (placesD a)
    ((FnV.fixed v).call (a.up.cp ((b.up.look (Num.norm (V.last _))).cp c.up)))

theorem boxD (a : Num A i) (b : Num A j) (c : Num A k) :
    D A (fun z => Box (i z) (j z) (k z)) := by
  have h := Num.tab (r:=fun z => look (k z)) a (c.up.look (Num.norm (V.last A)))
  apply D.and (h.eq c)
  fw

theorem stage_def (v : Inside f) : SeqDef M (Stage f) := by
  intro Γ A i j a b
  have t := Num.norm (V.last A)
  have u := Num.norm (V.last A.up)
  apply D.and
  · apply D.allN
    exact (t.lt (placesD a.up)).imp
      (boxD a.up (stretchD (Num.const _) a.up) (b.up.look t))
  apply D.allN
  apply D.imp (t.lt a.up)
  apply D.allN
  apply D.imp (u.lt (placesD a.up.up))
  have c := valueD v a.up.up b.up.up t.up
  have e := stretchD ((b.up.up.look u).look t.up) (stepSizeD a.up.up)
  have r := (placesD a.up.up).add (placesD a.up.up)
  exact (c.le (e.add r)).and (e.le (c.add r))

theorem stage_inside (v : Inside f) (n : N M) : Inside (stageMap f n) :=
  graph_exists ((FnV.fixed v).call ((Num.const _).cp (Num.norm (V.root M))))

theorem stage_exists (v : Inside f) (r : totalBox f) (n : N M) :
    ∃ z, Stage f n z := by
  obtain ⟨z,b,u⟩ := barycenter (stage_inside v n) (r n) (pow_pos _) (depth_large (stepSize n))
  refine ⟨tab (places n) z,fun t h => ?_,fun i h t p => ?_⟩
  · unfold places; rw [look_tab b h]; exact u.1 _ h
  have w := stage_inside v n
  have a : Inside (fun j => stageMap f n (cp (z j) i)) :=
    graph_exists ((FnV.fixed w).call (((FnV.fixed b).call (Num.norm (V.root _))).cp (Num.const _)))
  have c : Inside (fun j => stageMap f n (cp (look (tab (places n) z) j) i)) :=
    graph_exists ((FnV.fixed w).call (((Num.const _).look (Num.norm (V.root _))).cp (Num.const _)))
  have e (j) (y : j < places n) :
      stageMap f n (cp (look (tab (places n) z) j) i) = stageMap f n (cp (z j) i) := by
    rw [look_tab b y]
  have s := anti (sum_sub c a (n:=places n) (fun j y => .inl (e j y)))
    (sum_sub a c (fun j y => .inl (e j y).symm))
  dsimp only
  unfold places at s ⊢
  rw [s,look_tab b p]
  exact u.2 i h t p

def instanceAt (f : Fn M) (n : N M) := minim (Stage f n)

theorem instance_inside (v : Inside f) : Inside (instanceAt f) :=
  graph_exists (minD (P:=fun z => Stage f (asN M z))
    (stage_def v (Num.norm (V.root M)).up (Num.norm (V.last _))))

theorem stage_spec (v : Inside f) (r : totalBox f) (n : N M) : Stage f n (instanceAt f n) :=
  (min_spec (P:=Stage f n) (fun u => stage_def v (Num.const _) u) (stage_exists v r n)).1

end RR.Internal.Cubical
