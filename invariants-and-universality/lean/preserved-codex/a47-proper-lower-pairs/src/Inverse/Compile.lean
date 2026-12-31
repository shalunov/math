import Inverse.Transfer
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted
noncomputable section
namespace Inverse
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
open Classical Computes
set_option maxHeartbeats 720000
set_option maxRecDepth 1100

variable {F : N M → N M → Real M → Prop} {D₀ : N M → Real M} {h : Fn M}

def finitePC (X : Real M) (F : N M → N M → Real M → Prop) :=
  ∀ {a b c : Fn M}, Computes (bit X) a → Computes (bit X) b → Computes (bit X) c →
    Check (bit X) (fun z => F (a z) (b z) (sample (c z)))

def finiteD (F : N M → N M → Real M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i n : Γ → N M} {x : Γ → Real M},
    Num A i → Num A n → RV A x → D A (fun z => F (i z) (n z) (x z))

def increasing (F : N M → N M → Real M → Prop) :=
  ∀ i, nested (F i)

def short (F : N M → N M → Real M → Prop) :=
  ∀ i n, Local n (F i n)

theorem compileMasks (d : finitePC X F) (t : short F) :
    ∃ h, Computes (bit X) h ∧
      ∀ i n, ExactMask (lo (h (cp i n))) n (F i n) ∧
        hi (h (cp i n)) = size (F i n) n := by
  let P := fun i => slice (F (lo i) (hi i)) (hi i)
  have c : Check (bit X) (fun i => P (lo i) (hi i)) := by
    apply ((levelPC ident.left.right ident.right).both
      (d ident.left.left ident.left.right ident.right)).congr
    intro i
    exact (slice_iff (t _ _) _).symm
  have l : ∀ i w, P i w → Level (hi i) w := fun _ _ ⟨a,b,_⟩ => ⟨a,b⟩
  let g := fun i w => if P i w then (1 : N M) else 0
  have m := Computes.tab (r:=g) (lastWordPC (o:=bit X) ident.right).succ (c.choose (kon 1) (kon 0))
  have u (i) : ExactMask (IU823FO.tab (S (lastWord (hi i))) (g i)) (hi i) (F (lo i) (hi i)) := by
    intro w
    have a : Inside (g i) := graph_exists (Num.cond
      (testRow (T:=P) c i (Num.norm (V.root M))) (Num.const 1) (Num.const 0))
    rw [Mask,lo_tab]
    change _ ↔ P i w
    by_cases b : w < S (lastWord (hi i))
    · rw [look_tab a b]
      by_cases z : P i w <;> simp [b,g,z,nz]
    exact iff_of_false (fun t => b t.1) (fun t => b (ltS.mpr (level_le _ _ (l _ _ t))))
  refine ⟨_,m.pair (countLevelPC (T:=P) c ident.right l),fun i n => ?_⟩
  have v := u (cp i n)
  simp only [lo_cp,hi_cp] at v
  simp only [lo_cp,hi_cp,P,size]
  exact ⟨v,trivial⟩

theorem realize (q : finitePC X F) (l : short F) (u : increasing F) :
    ∃ D₀ t, Computes (bit X) t ∧ Table D₀ t ∧
      ∀ i x, OpenAt (D₀ i) 0 x ↔ ∃ n, F i n x := by
  have s (i : N M) : ∃ U, ∀ n x, stage U 0 n x ↔ F i n x := by
    let w := Num.norm (V.root M)
    let H := fun v => F i (lo v) (sample v)
    obtain ⟨U,t⟩ := mark_set (fun _ => H)
      ((q (kon i) ident.right.left ident.right).localPred w)
    refine ⟨U,fun n x => ⟨?_,?_⟩⟩
    · rintro ⟨v,b,c,e⟩
      exact u i b x (l i _ _ x ((sample_mem _).same e) ((t _ _).mp c))
    intro h
    refine ⟨Cyl x n,by rw [Cyl,lo_tab]; exact refl _,(t _ _).mpr ?_,own _ _⟩
    unfold H
    rw [Cyl,lo_tab]
    exact l _ _ _ _ (agreeCyl (sample_mem (Cyl x n))) h
  let D₀ := fun i => (s i).choose
  have p (i n) : stage (D₀ i) 0 n = F i n :=
    funext fun x => propext ((s i).choose_spec n x)
  obtain ⟨t,a,b⟩ := compileMasks q l
  refine ⟨D₀,t,a,fun i n => ?_,fun i x => ?_⟩
  · change ExactMask _ n (stage _ _ n) ∧ _ = size (stage _ _ n) n
    rw [p]
    exact b _ _
  rw [covered]
  simp only [p]

theorem tableStageD (u : Computes (bit X) h) (d : Table D₀ h) :
    finiteD (fun i n => stage (D₀ i) 0 n) := by
  intro Γ A i n x a b c
  exact (bannedD ((FnV.fixed u.1).call (a.cp b)).lo c).congr
    (fun z => (d _ _).1.bans (stageL _ _ _) _)

theorem tableStagePC (u : Computes (bit X) h) (d : Table D₀ h) :
    finitePC X (fun i n => stage (D₀ i) 0 n) := by
  intro a b c l v w
  let r := (u.ap (l.pair v)).left
  let p := Computes.tab (r:=fun i => bit (sample (c i))) v (samplePC (w.ap ident.left) ident.right)
  apply ((Check.lt p r.left).both (Check.eq (r.look p) (kon 0)).neg).congr
  intro i
  exact ((d (a i) (b i)).1 _).trans
    ⟨fun ⟨x,e,g⟩ => stageL _ _ _ _ _ (by
        have u : InCyl (sample (c i)) (Cyl x (b i)) := e ▸ own (sample (c i)) (b i)
        exact agreeCyl u) g,fun g => ⟨_,rfl,g⟩⟩

end Inverse
