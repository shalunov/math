import CohenInternal.MixedTable
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

variable {E E' : M.obj → Prop} {P₁ Q₁ : Real M → Prop}

theorem cheapD (p : Op M) (j t u : N M) (B : Real M) (k : Num C I) :
    D C (fun z => Cheap p j t u (Cyl B (I z)) (I z)) := by
  have v := (cheapPC p (kon j) (kon t) (kon u) ident.left ident.right).localPred
    ((cylD (RV.const B) k).cp k)
  simpa only [lo_cp,hi_cp] using v

theorem last_cheap (p : Op M) (j t u : N M) (B : Real M)
    (y : ∃ k, k ≤ n ∧ Cheap p j t u (Cyl B k) k) :
    ∃ k, k ≤ n ∧ Cheap p j t u (Cyl B k) k ∧
      ∀ m, m ≤ n → Cheap p j t u (Cyl B m) m → m ≤ k := by
  let P := fun a => ∃ k, a ≤ k ∧ k ≤ n ∧ Cheap p j t u (Cyl B k) k
  have d : LocalPred M P := by
    intro Γ C I i
    apply D.exN
    let k := Num.norm (V.last C)
    exact (i.up.le k).and ((k.le (Num.const n)).and (cheapD p j t u B k))
  obtain ⟨v,h⟩ := y
  obtain ⟨a,⟨k,b,l,q⟩,g⟩ := max_index d ⟨v,zle _,h⟩
    ⟨S n,fun _ ⟨_,e,r,_⟩ => ltS.mpr (ll e r)⟩
  refine ⟨k,l,q,fun m u t => (total _ _).resolve_right fun x => ?_⟩
  exact g ⟨m,Sle.mpr (llt b x),u,t⟩

theorem ReverseTable.paid {r : Op M} (h : ReverseTable p r) (A : Real M) : WithinBudget A r := by
  intro V j t u n
  let B := join A V
  let e := cp (cp j t) u
  let X := atTest r A V
  by_cases b : ∃ w, Hit X e n w
  · obtain ⟨_,_,_,w,l,c,_⟩ := b
    obtain ⟨k,a,g,f⟩ := last_cheap p j t u B ⟨lo w,l,((h _ _ _ _ _ _).mp c).1⟩
    have y : size (stage X e n) n ≤ size (fun R => ByTime p t B R k) n := by
      apply size_mono (stageR _ _ _) (byTimeR _ _ _ _)
      rintro R ⟨v,b,m,z⟩
      obtain ⟨d,q⟩ := (h _ _ _ _ _ _).mp m
      have s := (level_has R v _).mp ⟨q.1,z⟩
      have w : ByTime p t B R (lo v) :=
        (byTime_iff _ _ _ _ _).mpr (by rw [← s];exact q)
      exact w.monotone (f _ b d)
    obtain ⟨m,rfl⟩ := apart a
    rw [size_scale (byTimeR p t B k) (byTimeL p t B k),byTime_size] at y
    exact ll (stretch_mono _ y) (scale_le (.inr g) _)
  have y : charge X e n = 0 := (Card.zero (P:=Hit X e n) (fun w t => b ⟨w,t⟩)).value
  change stretch (charge X e n) _ ≤ _
  rw [y,zero_stretch];exact zle _

def Unpriced (p : Op M) (t : N M) (B R : Real M) := ∃ h, ByTime p t B R h

theorem unpriced_true (t : N M) (g : run p (graph (join B R)) = graph Z) :
    Unpriced p t B R ↔ Mask (hi t) (Cyl Z (lo t)) := by
  obtain ⟨d,v⟩ := writes_true g (lo t)
  have l : Level (lo t) (Cyl Z (lo t)) := ⟨Z,rfl⟩
  constructor
  · rintro ⟨_,w,_,a,u,h⟩
    rwa [← h.unique v a l]
  intro b
  exact ⟨d,_,ltS.mpr (level_le _ _ l),l,b,v⟩

theorem ReverseTable.success {r : Op M} (h : ReverseTable p r) {V : Real M}
    {j t u : N M} (g : run p (graph (join (join A V) R)) = graph Z)
    (a : Mask (hi t) (Cyl Z (lo t))) (b : ∀ k, Cheap p j t u (Cyl (join A V) k) k) :
    OpenAt (atTest r A V) (cp (cp j t) u) R := by
  obtain ⟨k,v⟩ := (unpriced_true _ g).mpr a
  exact (h.at_pair _ _ _ _ _ _).mpr ⟨k,b _,v⟩

end CohenWords.Internal
