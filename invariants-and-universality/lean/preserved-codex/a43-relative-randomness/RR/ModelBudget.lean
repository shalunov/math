import RR.ModelCone
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

/-- In the internal natural numbers there is at most one marked word
per length in each level, and no word shorter than j+2 at level j. -/
structure Sparse (W : Real M) : Prop where
  long : ∀ j w, Mark W j w → S j < lo w
  unique : ∀ j w v, Mark W j w → Mark W j v → lo w = lo v → w = v

theorem Sparse.empty (h : Sparse W) (l : n ≤ S j) : charge W j n = 0 := by
  apply Card.value
  apply Card.zero
  rintro _ ⟨_,_,w,b,m,_⟩
  exact nlt (ll b l) (h.long _ _ m)

def newWord (W : Real M) (j n : N M) (a : Real M) :=
  stage W j (S n) a ∧ ¬stage W j n a

theorem newRegion (W : Real M) (j n : N M) : Region M (newWord W j n) :=
  fun a => (stageD (RV.const W) (Num.const _) (Num.const _) a).and
    (stageD (RV.const W) (Num.const _) (Num.const _) a).neg

theorem marked {a : Real M} (h : newWord W j n a) :
    ∃ w, lo w = S n ∧ Mark W j w ∧ InCyl a w := by
  obtain ⟨⟨w,l,u,t⟩,e⟩ := h
  exact ⟨w,l.resolve_right (fun v => e ⟨w,ltS.mp v,u,t⟩),u,t⟩

theorem Sparse.inc (h : Sparse W) (j n : N M) : size (newWord W j n) (S n) ≤ 1 := by
  by_cases u : ∃ a, newWord W j n a
  · obtain ⟨a,g⟩ := u
    obtain ⟨w,l,m,b⟩ := marked g
    apply (size_card (newRegion W j n) (S n)).subset
      (Card.one (P:=fun i => i = Cyl a (S n)) (fun _ => Iff.rfl))
    rintro _ ⟨r,rfl,t⟩
    obtain ⟨v,e,f,y⟩ := marked t
    obtain rfl := h.unique j w v m f (l.trans e.symm)
    apply cyl_eq
    rw [← l]
    exact y.same b
  have z : size (newWord W j n) (S n) = 0 :=
    (Card.zero (P:=slice (newWord W j n) (S n))
      (fun _ ⟨a,_,p⟩ => u ⟨a,p⟩)).value
  rw [z];exact zle _

theorem Sparse.step (h : Sparse W) (j n : N M) :
    S (charge W j (S n)) ≤ plus (S (charge W j n)) (S (charge W j n)) := by
  have t (a : Real M) : stage W j (S n) a ↔ stage W j n a ∨ newWord W j n a := by
    by_cases u : stage W j n a
    · exact iff_of_true (stage_mono (.inr (next n)) _ u) (.inl u)
    simp [newWord,u]
  change S (size (stage W j (S n)) (S n)) ≤ plus (S (size (stage W j n) n)) (S (size (stage W j n) n))
  rw [size_add (stageR _ _ _) (newRegion _ _ _) ((stageL _ _ _).upward (.inr (next n)))
    (fun _ p q => q.2 p) t,size_succ (stageR _ _ _) (stageL _ _ _),ps,sp]
  have g := monoS (monoR (plus (size (stage W j n) n) (size (stage W j n) n)) (h.inc j n))
  simpa only [show (1 : N M) = S 0 from rfl,ps,p0] using g

theorem Sparse.budget (h : Sparse W) : Budget W := by
  intro j n
  have b (a : N M) : S j ≤ a → stretch (S (charge W j a)) (S j) ≤ pow a := by
    apply D.ind (r:=fun i => S j ≤ i → stretch (S (charge W j i)) (S j) ≤ pow i) _ _ _ a
    · let t := Num.norm (V.root M)
      exact ((Num.const (S j)).le t).imp ((stretchD (chargeD (RV.const W)
        (Num.const j) t).s (Num.const _)).le (stretchD (Num.const _) t))
    · exact fun u => (lt0 _ (Sle.mp u)).elim
    intro i ih l
    rcases l with e|l
    · rw [h.empty (.inl e.symm),← e]
      exact refl _
    apply ll (stretch_mono _ (h.step j i))
    rw [stretch_add,pow,stretch_s 1 i]
    exact sum_mono (ih (ltS.mp l)) (ih (ltS.mp l))
  rcases total (S j) n with p|p
  · exact ll (stretch_mono _ (.inr (next _))) (b n p)
  rw [h.empty (.inr p),zero_stretch]
  exact zle _

end RR.Internal
