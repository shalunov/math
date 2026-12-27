import J821Union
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

variable {F : N M → N M → Prop} {P : N M → Prop} {k m n : N M}

theorem cover_bound (p : LocalPred M P) (b : Bounded P)
    (d : SeqDef M F) (e : ∀ x, P x → ∃ i, F i x) :
    ∃ j, ∀ x, P x → Rows F j x := by
  obtain ⟨m,l⟩ := b
  have c : ∃ j, ∀ x, x < m → P x → Rows F j x := by
    apply D.ind (r:=fun m => ∃ j, ∀ x, x < m → P x → Rows F j x) _ _ _ m
    · apply D.exN; apply D.allN
      let t := Num.norm (V.root M)
      let j := Num.norm (V.last (base M))
      let x := Num.norm (V.last (base M).up)
      exact (x.lt t.up.up).imp ((p x).imp (d.rows j.up x))
    · exact ⟨0,fun _ t => (lt0 _ t).elim⟩
    · rintro i ⟨j,q⟩
      by_cases a : P i
      · obtain ⟨k,r⟩ := e _ a
        refine ⟨S (plus j k),fun x hx g => ?_⟩
        rcases ltS.mp hx with rfl|t
        · exact ⟨k,llt (leQ _ _) (next _),r⟩
        obtain ⟨u,hu,ru⟩ := q _ t g
        exact ⟨u,trans (tll hu (leP _ _)) (next _),ru⟩
      · exact ⟨j,fun x hx g => q _ ((ltS.mp hx).resolve_left (fun r => a (r ▸ g))) g⟩
  obtain ⟨j,r⟩ := c
  exact ⟨j,fun i g => r i (l i g) g⟩

theorem geom_cover (c : Card P (count P)) (p : LocalPred M P)
    (d : SeqDef M F) (sub : ∀ i w, F i w → Level n w)
    (cap : ∀ i, stretch (count (F i)) (plus k (S i)) ≤ pow n)
    (e : ∀ x, P x → ∃ i, F i x) :
    stretch (count P) k ≤ pow n := by
  obtain ⟨j,h⟩ := cover_bound p c.bounded d e
  exact ll (stretch_mono k (c.subset (rows_card d sub j) h)) (geom_sum d sub cap j)

theorem sized_cover (c : Card P (count P)) (d : SeqDef M F)
    (sub : ∀ i w, F i w → Level n w)
    (cap : ∀ i, Level m i → stretch (count (F i)) (plus k m) ≤ pow n)
    (e : ∀ x, P x → ∃ i, Level m i ∧ F i x) :
    stretch (count P) k ≤ pow n := by
  obtain ⟨u,r⟩ := level_count m
  let G := fun i => F (val M u i)
  have g : SeqDef M G := fun a b => d (Num.val (V.const _) a) b
  have s : ∀ i w, G i w → Level n w := fun _ => sub _
  have b : ∀ x, P x → Rows G (pow m) x := by
    intro x h
    obtain ⟨w,l,t⟩ := e x h
    obtain ⟨i,j,rfl⟩ := (r.2 _).mp l
    exact ⟨i,j,t⟩
  exact ll (stretch_mono k (c.subset (rows_card g s _) b))
    (scaled_sum g s (fun _ l => cap _ (r.has l)))

def combine (F : N M → N M → Prop) (m w : N M) :=
  ∃ i, Level m i ∧ F i w

theorem combined (d : SeqDef M F) (b : Num A i) (c : Num A j) :
    D A (fun a => combine F (i a) (j a)) := by
  apply D.exN
  let u := Num.norm (V.last A)
  exact (levelD b.up u).and (d u c.up)

def unword (w : N M) := tape (fun i => look w i)
theorem unwordD (b : Num A i) : RV A (fun a => unword (i a)) :=
  FnV.tape (t:=fun t n => look (i t) n) (b.up.look (Num.norm (V.last _)))
theorem unword_cyl (w : N M) : InCyl (unword w) w := by
  have h : Inside (fun i => look w i) := graph_exists (by fw)
  exact fun i _ => h.bit_tape i

theorem paired_pre (a b : Real M) (m : N M) :
    Prefix (paired a b) (paired (unword (Cyl a m)) (unword (Cyl b m))) m :=
  fun i e => by rw [paired,paired,agreeCyl (unword_cyl (Cyl a m)) i e,agreeCyl (unword_cyl (Cyl b m)) i e]

end IU821FO

