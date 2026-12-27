import IntegralBounded1636

/-! Specialization to the actual n-torsion of an unrestricted named
abelian group. All n occur in a single type of generator labels. -/
noncomputable section
namespace IU.Model1636.Integral
open IU1632 IU1645
open scoped Classical
abbrev Tag := V × ℕ
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
    {G : GroupName A lam} {h : G.abelian ⊤}
namespace Sec

def killed (n : ℕ) (x : Sec h) : A := (n • x).val.agree G.unit

theorem killed_iff {n : ℕ} {x : Sec h} :
    p ≤ killed n x ↔ n • restrict p x = 0 := by
  have e := restrict_iff (p := p) (x := n • x) (y := 0)
  rw [map_nsmul,map_zero] at e
  exact e.symm

def torsion (h : G.abelian ⊤) (n : ℕ) : AddSubgroup (Sec h) where
  carrier := {x | n • x = 0}
  zero_mem' := smul_zero n
  add_mem' := fun {x y} hx hy =>
    (smul_add n x y).trans (by rw [show n • x = 0 from hx,show n • y = 0 from hy,zero_add])
  neg_mem' := fun {x} hx => (smul_neg n x).trans (by rw [show n • x = 0 from hx,neg_zero])

theorem bound (n : ℕ) (x : torsion h n) : n • x = 0 :=
  Subtype.ext (show n • x.val = 0 from x.property)

def act (h : G.abelian ⊤) (n : ℕ) : Action A (torsion h n) where
  cut p :=
    { toFun := fun x => ⟨restrict p x.val,by
        change n • restrict p x.val = 0
        rw [← map_nsmul,show n • x.val = 0 from x.property,map_zero]⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  down := fun {_ _} hp x => Subtype.ext ((action h).down hp x.val)

def torsionGen (h : G.abelian ⊤) (n : ℕ) (i : Tag) : torsion h n :=
  ⟨restrict (killed n (gen h i.1)) (gen h i.1),killed_iff.mp le_rfl⟩

theorem torsion_locate (n : ℕ) (p : A) (hp : ⊥ < p) (x : torsion h n) (k : ℕ) :
    ∃ q, ⊥ < q ∧ q ≤ p ∧ ∃ i : Tag, i.2 = k ∧
      (act h n).cut q (torsionGen h n i) = (act h n).cut q x := by
  obtain ⟨q,hq,hqp,i,hi⟩ := locate x.val hp
  have hqk : q ≤ killed n (gen h i) := by
    rw [killed_iff,← hi,← map_nsmul,show n • x.val = 0 from x.property,map_zero]
  exact ⟨q,hq,hqp,(i,k),rfl,Subtype.ext (((action h).down hqk (gen h i)).trans hi.symm)⟩

theorem torsion_basis (h : G.abelian ⊤) (n : ℕ) (hn : 0 < n) :
    ∃ s, Pure (act h n) (torsionGen h n) Prod.snd s ∧
      ∀ x : torsion h n, (act h n).seen (torsionGen h n) s x = ⊤ := by
  obtain ⟨s,hs,hm⟩ := maximal (act h n) (torsionGen h n) Prod.snd
  exact ⟨s,hs,complete_bounded hs hm hn (bound n) (torsion_locate n)⟩
end Sec
end IU.Model1636.Integral
