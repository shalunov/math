import J821Open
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

def Below (U : Real M) (k b : N M) := ¬ ∃ n, Reaches U 0 k b n
def Optimal (P : Real M → Prop) (k : N M) (U : Real M) :=
  P U ∧ ∃ b, Below U k (S b) ∧ ∀ V : Real M, P V → ∃ m, Reaches V 0 k b m

variable {P : Real M → Prop} {U V : Real M} {k b m : N M}

theorem belowD (d : RV A x) (a : Num A i) (c : Num A j) :
    D A (fun t => Below (x t) (i t) (j t)) := by
  apply D.neg; apply D.exN
  exact reachesD d.up (Num.const _) a.up c.up (Num.norm (V.last A))

theorem optimalD {F : N M → Real M → Prop} (d : ChoiceDef M F)
    (a : Num A i) (b : Num A j) (s : RV A x) :
    D A (fun t => Optimal (F (i t)) (j t) (x t)) := by
  apply D.and (d a s); apply D.exN
  let u := Num.norm (V.last A)
  let v := RV.view (V.last A.up)
  apply D.and (belowD s.up b.up u.s)
  apply allR; apply D.imp (d a.up.up v); apply D.exN
  exact reachesD v.up (Num.const _) b.up.up.up u.up.up (Num.norm (V.last _))

theorem optimal (p : Region M P) (e : ∃ U, P U) (k : N M) : ∃ U, Optimal P k U := by
  let T := fun b => ∃ U : Real M, P U ∧ Below U k b
  have d : LocalPred M T := by
    intro Γ A i u
    apply D.exR
    let v := RV.view (V.last A)
    exact (p v).and (belowD v (Num.const _) u.up)
  obtain ⟨V,w⟩ := e
  obtain ⟨j,⟨U,t,r⟩,l⟩ := Machine.least (P:=T) (d (Num.norm (IU823FO.V.root M)))
    ⟨S (pow k),V,w,fun ⟨_,h⟩ => nlt (reaches_le h) (next _)⟩
  rcases casesN j with rfl|⟨i,rfl⟩
  · exact (r ⟨0,by unfold Reaches; rw [zero_stretch]; exact zle _⟩).elim
  exact ⟨U,t,i,r,fun W h => not_not.mp (fun z => l i (next _) ⟨W,h,z⟩)⟩

theorem optimize {F : N M → Real M → Prop} {r : Fn M}
    (ad : AD M) (d : ChoiceDef M F) (a : Inside r) (e : ∀ i, ∃ U, F i U) :
    ∃ G : M.obj, ∀ i, Optimal (F i) (r i) (entry M G i) :=
  real_choice (P:=fun i => Optimal (F i) (r i)) ad
    (fun u t => optimalD d u ((FnV.fixed a).call u) t)
    (fun i => optimal (P:=F i) (fun v => d (Num.const _) v) (e i) (r i))

def Gap (U V : Real M) (m n : N M) (a : Real M) := stage U 0 n a ∧ ¬stage V 0 m a
theorem gapR (U V : Real M) (m n : N M) : Region M (Gap U V m n) :=
  fun v => (stageR U 0 n v).and (stageR V 0 m v).neg

theorem gap_size (h : Below U k (S b)) (v : Reaches V 0 k b m)
    (d : Under V U 0 0) {n : N M} (l : m ≤ n) :
    stretch (size (Gap U V m n) n) k ≤ pow n := by
  have q : stretch b n ≤ stretch (size (stage V 0 m) n) k := by
    obtain ⟨e,rfl⟩ := apart l
    rw [size_scale (stageR _ _ _) (stageL _ _ _),stretch_swap,stretch_assoc]
    exact stretch_mono e v
  have r : charge U 0 n = plus (size (stage V 0 m) n) (size (Gap U V m n) n) := by
    apply size_add (T:=stage U 0 n) (stageR _ _ _) (gapR _ _ _ _)
      ((stageL _ _ _).upward l) (fun _ x y => y.2 x)
    intro a
    exact ⟨fun t => if f : stage V 0 m a then .inl f else .inr ⟨t,f⟩,
      fun t => t.elim (fun g => stage_mono l _ (d _ _ g).2) And.left⟩
  exact reach_gap q (fun t => h ⟨n,by unfold Reaches; rw [r]; exact t⟩)

theorem approximate (opt : Optimal P k U) (hv : P V) (d : Under V U 0 0) :
    ∃ m, ∃ E : Real M, Bound E k ∧
      ∀ a, OpenAt U 0 a → stage V 0 m a ∨ OpenAt E k a := by
  obtain ⟨_,b,h,u⟩ := opt
  obtain ⟨m,g⟩ := u V hv
  obtain ⟨E,l,e⟩ := shrink U k m (P:=fun a => ¬stage V 0 m a)
    (fun t => (stageR _ _ _ t).neg) (stageL _ _ _).neg.overt
  refine ⟨m,E,(bound_iff _ _).mpr ?_,fun a p =>
    if q : stage V 0 m a then .inl q else .inr ((e _).mpr ⟨p,q⟩)⟩
  intro n
  rcases total m n with r|r
  · exact ll (stretch_mono _ (size_mono (stageR E k n) (gapR U V m n) n
      (fun a f => ⟨(l _ _ f).2,((e a).mp (stage_open _ f)).2⟩))) (gap_size h g d r)
  have z : ∀ w, ¬ Hit E k n w :=
    fun _ ⟨_,_,f⟩ => nlt (l _ _ f).1 r
  rw [charge,(Card.zero z).value,zero_stretch]
  exact zle _

theorem self_under (U : Real M) : Under U U 0 0 := fun _ _ h => ⟨zle _,h⟩
theorem truncate_open (U : Real M) (k : N M) :
    ∃ m, ∃ E : Real M, Bound E k ∧
      ∀ a, OpenAt U 0 a → stage U 0 m a ∨ OpenAt E k a := by
  obtain ⟨m,b,h,r⟩ := near_stage U 0 k
  exact approximate (P:=fun V => V.v = U.v)
    ⟨rfl,b,r,fun W t => ⟨m,by rw [Real.ext t]; exact h⟩⟩ rfl (self_under _)
end IU821FO
