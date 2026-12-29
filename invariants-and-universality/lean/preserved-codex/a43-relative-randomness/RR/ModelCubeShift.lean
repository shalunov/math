import RR.ModelCubeQuotient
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

def Breaks (n x d t : N M) := ∃ i, i < d ∧ Jump n (lo (look x i)) t

theorem breaksD (n x : N M) : SeqDef M (Breaks n x) := by
  intro Γ A i j u v
  apply D.exN
  have a := Num.norm (V.last A)
  exact (a.lt u.up).and (jumpD _ ((Num.const _).look a).lo v.up)

theorem few_breaks (n x d : N M) :
    tally (Breaks n x d) (pow n) ≤ d := by
  have c (i) : LocalPred M (Breaks n x i) := fun t => breaksD _ _ (Num.const _) t
  apply D.ind (r:=fun i => tally (Breaks n x i) (pow n) ≤ i) _ _ _ d
  · have z := Num.norm (V.root M)
    exact (Lottery.tallyD (P:=fun w => Breaks n x (asN M w))
      (breaksD _ _ z.up (Num.norm (V.last _))) (Num.const _)).le z
  · exact .inl (Card.eq (tally_card (c _) _) (Card.zero (fun _ h => by
      obtain ⟨i,a,_⟩ := h.1;exact lt0 _ a)))
  intro i ih
  have b := sum_mono ih (single_jump (lo (look x i)) n)
  rw [show (1:N M) = S 0 from rfl,ps,p0] at b
  refine ll (tally_union (c i) (fun t => jumpD _ (Num.const _) t) (c _) ?_) b
  rintro t _ ⟨j,k,a⟩
  rcases ltS.mp k with rfl|v
  · exact .inr a
  exact .inl ⟨_,v,a⟩

def corner (x i : N M) := lo (look x i)

def rounded (d n x t : N M) :=
  tab d (fun i => down n (plus (corner x i) t))

def Box (d m x : N M) := code d x ∧ ∀ i, i < d → look x i ≤ m

theorem cornerD (u : Num A i) (v : Num A j) :
    Num A (fun z => corner (i z) (j z)) := (u.look v).lo

theorem roundedD (d n : N M) (u : Num A i) (v : Num A j) :
    Num A (fun z => rounded d n (i z) (j z)) :=
  Num.tab (r:=fun z a => down n (plus (corner (i z) a) (j z))) (Num.const _)
    (downD (Num.const _) ((cornerD u.up (Num.norm (V.last _))).add v.up))

theorem rounded_in (n x t : N M) :
    Inside (fun i => down n (plus (corner x i) t)) :=
  graph_exists (downD (Num.const _)
    ((cornerD (Num.const _) (Num.norm (V.root _))).add (Num.const _)))

theorem look_round (b : a < d) (n x t : N M) :
    look (rounded d n x t) a = down n (plus (corner x a) t) :=
  look_tab (rounded_in _ _ _) b

theorem corner_bound (c : cell d l x) (b : a < d) : corner x a ≤ l := by
  rcases c.2 a b with ⟨_,r,q⟩|⟨_,r,q⟩
  · rw [corner,q,lo_cp];exact r
  rw [corner,q,lo_cp];exact .inr r

theorem rounded_box (c : cell d (stretch m n) x) (b : t < pow n) :
    Box d m (rounded d n x t) := by
  refine ⟨code_tab d (rounded_in _ _ _),fun i u => ?_⟩
  rw [look_round u]
  exact round_cap (corner_bound c u) b

theorem sub_corner (u : Subcell d x y) (b : a < d) :
    corner y a = corner x a ∨ corner y a = S (corner x a) := by
  unfold corner
  rcases u a b with e|⟨r,v,h|h⟩
  · rw [e];exact .inl rfl
  · rw [v,h,lo_cp,lo_cp];exact .inl rfl
  rw [v,h,lo_cp,lo_cp];exact .inr rfl

theorem same_rounded (u : Subcell d x y) (b : t < pow n) (e : ¬Breaks n x d t) :
    rounded d n y t = rounded d n x t := by
  apply tab_eq (rounded_in _ _ _) (rounded_in _ _ _)
  intro a h
  rcases sub_corner u h with p|p
  · rw [p]
  rw [p];exact no_jump b (fun v => e ⟨_,h,v⟩)

end RR.Internal.Cubical
