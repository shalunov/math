import I8111Diagram

/-! Every section at or above the stabilization level extends uniquely through the internal inverse diagram. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Tower
universe u
variable {M : Model.{u}}
open Classical Internal
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M} {ι : Γ → N M}
variable {E Z : M.obj}

variable {Φ : N M → M.obj → Prop} {π : N M → M.obj → M.obj}


theorem dependent {R : N M → M.obj → M.obj → Prop}
    (ac : Brief824.Relative.choice M.toSets) (a : Test M Φ)
    (d : ∀ {Γ : Type u} {C : Ctx M Γ} {i : Γ → N M} {u v : Γ → M.obj},
      Num C i → V C u → V C v → D C (fun j => R (i j) (u j) (v j)))
    (start : Φ 0 x) (step : ∀ i y, Φ i y → ∃ z, R i y z ∧ Φ (S i) z) :
    ∃ b, ExactSeq M b ∧ atRow b 0 = x ∧ ∀ i, Φ i (atRow b i) ∧ R i (atRow b i) (atRow b (S i)) := by
  let P := fun y => Φ (idx M y) (secondObj M y)
  let W := fun y z => idx M z = S (idx M y) ∧ R (idx M y) (secondObj M y) (secondObj M z)
  have e : P (M.ordered (0 : N M).v x) := by simpa only [P,idx,fst_pair,snd_pair,asN_v] using start
  have t : RelationD M W := fun u v => ((idxD v).eq (idxD u).s).and (d (idxD u) (IU8111.sndD u) (IU8111.sndD v))
  have next (y) (v : P y) : ∃ z, W y z ∧ P z := by
    obtain ⟨z,h,u⟩ := step _ _ v
    exact ⟨M.ordered (S (idx M y)).v z,by
      simp only [W,P,idx,fst_pair,snd_pair,asN_v]; exact ⟨⟨trivial,h⟩,u⟩⟩
  obtain ⟨g,_,b,r⟩ := class_dc ac (P:=P) (fun a' => a (idxD a') (IU8111.sndD a')) t e next
  have number (i : N M) : idx M (atRow g i) = i := by
    apply D.ind (r:=fun j => idx M (atRow g j) = j) _ _ _ i
    · let n := Num.norm (V.root M)
      exact (idxD ((V.const g).rd n.v)).eq n
    · simp only [idx,atRow,b,fst_pair,asN_v]
    intro j ih
    exact (r j).2.1.trans (congrArg S ih)
  obtain ⟨B,j,f⟩ := exact_seq (f:=fun i => secondObj M (atRow g i))
    (IU8111.sndD ((V.const g).rd (Num.norm (V.root M)).v))
  refine ⟨B,j,by rw [atRow,f,atRow,b,snd_pair],fun i => ?_⟩
  rw [atRow,atRow,f,f]
  have o := (r i).1
  have h := (r i).2.2
  unfold P at o
  have v : idx M (read M g i.v) = i := number i
  rw [v] at o h
  exact ⟨o,h⟩

theorem Diagram.through (a : Diagram Φ π l) (ac : Brief824.Relative.choice M.toSets)
    (u : l ≤ n) (t : Φ n x) : ∃ b, Thread Φ π b ∧ atRow b n = x := by
  obtain ⟨g,h,e⟩ := a.below t
  let P := fun i y => Φ i y ∧ (i ≤ n → y = atRow g i)
  have d : Test M P := fun i y => (a.test i y).and ((i.le (Num.const n)).imp (y.eq ((V.const g).rd i.v)))
  have m (i) (r : i ≤ n) : Φ i (atRow g i) := by
    rcases r with rfl|r
    · rwa [e]
    exact (h i r).1
  have step (i y) (v : P i y) : ∃ z, π i z = y ∧ P (S i) z := by
    rcases split_lt i n with r|r
    · exact ⟨_,(h i r).2.trans (v.2 (le_of_lt r)).symm,m _ (Sle.mpr r),fun _ => rfl⟩
    obtain ⟨z,p,q,_⟩ := a.unique _ (ll u r) _ v.1
    exact ⟨z,q,p,fun l' => (nlt r (Sle.mp l')).elim⟩
  obtain ⟨b,j,_,f⟩ := dependent (R:=fun i y z => π i z = y) ac d (fun i y z => (a.op i z).eq y)
    (x:=atRow g 0) ⟨m _ (zle _),fun _ => rfl⟩ step
  exact ⟨b,⟨j,fun i => ⟨(f i).1.1,(f i).2⟩⟩,((f n).1.2 (refl _)).trans e⟩

theorem seq_ext (a : ExactSeq M b) (d : ExactSeq M g)
    (e : ∀ i : N M, atRow b i = atRow g i) : b = g := by
  apply M.ext
  intro z
  rw [a,d]
  exact exists_congr fun i => by rw [show read M b i.v = read M g i.v from e i]

theorem Diagram.ext (t : Diagram Φ π l) (u : l ≤ n) (a : Thread Φ π b) (d : Thread Φ π g)
    (e : atRow b n = atRow g n) : b = g := by
  apply seq_ext a.1 d.1
  apply D.ind (r:=fun i => atRow b i = atRow g i)
  · let i := Num.norm (V.root M)
    exact ((V.const b).rd i.v).eq ((V.const g).rd i.v)
  · exact a.down d e (zle _)
  intro i h
  rcases split_lt i n with r|r
  · exact a.down d e (Sle.mpr r)
  obtain ⟨z,_,_,m⟩ := t.unique i (ll u r) _ (a.2 i).1
  exact (m _ (a.2 _).1 (a.2 i).2).trans (m _ (d.2 _).1 ((d.2 i).2.trans h.symm)).symm

end IU8111DC.TreeGame.Challenge.Tower
