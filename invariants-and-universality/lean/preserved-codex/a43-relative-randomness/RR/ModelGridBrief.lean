import RR.ModelCubeAlternative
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

open Energy
variable {o : Op M} {e : N M} {baseTape : Real M}

open Representation Joint
variable {B R T U X Y : Real M} {p₁ q₁ : Op M}

def trim (p : Op M) (n : N M) : Op M where
  live z := p.live z ∧ short (p.need z) n
  need := p.need
  test := p.test.both (checkEvery (T:=fun i j => look (p.need i) j < n)
    (Check.lt ((p.asks.ap ident.left).look ident.right) (kon n)) p.asks.left)
  asks := p.asks

theorem short_pack (X : Real M) (n : N M) :
    ∃ w, Shows w X ∧ short w n ∧ ∀ i, i < n → bit X i = 1 → Representation.Covered w i := by
  by_cases a : ∃ i, i < n ∧ bit X i = 1
  · obtain ⟨i,y,z⟩ := a
    let f := fun j => if bit X j = 1 then j else i
    let k := Num.norm (V.root M)
    have u : Inside f := graph_exists (Num.cond ((bitD (RV.const _) k).eq (Num.const _)) k (Num.const _))
    refine ⟨tab n f,?_,?_,fun j r b => ⟨j,by rwa [lo_tab],?_⟩⟩
    · intro j r
      rw [lo_tab] at r
      rw [look_tab u r]
      unfold f
      split <;> assumption
    · intro j r
      rw [lo_tab] at r
      rw [look_tab u r]
      unfold f
      split <;> assumption
    rw [look_tab u r]
    exact ite_eq_left b
  refine ⟨tab 0 (bit X),?_,?_,fun i y b => (a ⟨i,y,b⟩).elim⟩ <;>
    intro i r <;> rw [lo_tab] at r <;> exact (lt0 _ r).elim

theorem trim_pull (p : Op M) (B r : Real M) (n j : N M) :
    Hits (pull (trim p n)) (data B r) j ↔ Brief (pull p) B j n r := by
  simp only [Hits,Brief,Fires,pull,trim,lo_cp,hi_cp,Batch]
  constructor
  · rintro ⟨u,⟨l,a,v⟩,z⟩
    obtain ⟨s,h,d,e⟩ := short_pack (data B r) n
    refine ⟨cp (lo u) (cp (lo (hi u)) s),?_⟩
    simp only [lo_cp,hi_cp]
    refine ⟨⟨⟨l,a,fun i t => ⟨(v i t).1.1,?_⟩⟩,h⟩,d⟩
    intro k b
    obtain ⟨y,p,q⟩ := e _ ((v i t).1.2 k b) (shown_sub (v i t).2 z k b)
    exact ⟨y,p,q.symm⟩
  rintro ⟨u,⟨⟨l,a,v⟩,z⟩,d⟩
  refine ⟨u,⟨l,a,fun i t => ⟨⟨(v i t).1,?_⟩,(v i t).2⟩⟩,z⟩
  intro k b
  obtain ⟨y,f,q⟩ := (v i t).2 k b
  rw [q]
  exact d _ f

theorem trim_budget (b : ∀ x, Budget (readings (pull p₁) B x)) (n : N M) (x : Real M) :
    Budget (readings (pull (trim p₁ n)) B x) := by
  intro j t
  apply ll _ (b x j t)
  apply stretch_mono
  apply (hit_count _ _ _).subset (hit_count _ _ _)
  rintro w ⟨r,e,u,l,y,c⟩
  refine ⟨r,e,u,l,?_,c⟩
  rw [Mark,← bit_one,readings,listed] at y ⊢
  exact (Representation.hits_iff _ _ _ _).mpr ⟨n,(trim_pull _ _ _ _ _).mp y⟩

end RR.Internal.Cubical
