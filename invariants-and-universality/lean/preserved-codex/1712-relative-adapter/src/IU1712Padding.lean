import IU1712Families
/-! Padding within the represented extension. Pair membership in E is
restricted to the source vertices, so deleting unused source rows
requires no new set. Adding isolated vertices changes no distance test. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing MixedBV.Ground ZFSet
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical

variable {U O X Y Z D H E F K J R : ZFSet.{u}} {m : Arrow}

theorem Shape.ends (h : Shape X D) {x y : ZFSet.{u}} (e : ZFSet.pair x y ∈ D) :
    x ∈ X ∧ y ∈ X :=
  ZFSet.pair_mem_prod.mp (ZFSet.mem_prod.mpr (h.1 _ e))

theorem Legal.pad (h : Legal m U O Y X D) (empty : (∅ : ZFSet) ∈ U) (s : X ⊆ Y) : Legal m U O Y Y D := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro e he
    obtain ⟨x,hx,y,hy,rfl⟩ := h.1.1 _ he
    exact ⟨_,s hx,_,s hy,rfl⟩
  · intro x _ y _ e
    exact h.1.2 _ (h.1.ends e).1 _ (h.1.ends e).2 e
  · intro x hx
    by_cases hx' : x ∈ X
    · obtain ⟨a,ha,t,ht,k,f⟩ := h.2.1 x hx'
      exact ⟨a,ha,t,ht,k,fun z _ e => f z (h.1.ends e).2 e⟩
    · exact ⟨x,hx,_,empty,fun _ _ _ _ _ _ _ _ e => (notMem_empty _ e).elim,
        fun _ _ e => (hx' (h.1.ends e).1).elim⟩
  · cases m with
    | ordinary | valency => rfl
    | forest =>
      change Leaves U O Y D
      intro T ht _ finite nonempty
      by_cases sub : ∀ z ∈ T, z ∈ X
      · exact h.2.2 T ht sub finite nonempty
      push Not at sub
      obtain ⟨z,hz,out⟩ := sub
      exact ⟨z,hz,fun _ _ _ _ e => (out (h.1.ends e).1).elim⟩

theorem MapTest.restrictSource (h : MapTest m U O Y D Z H E) (s : X ⊆ Y)
    (d : Shape X D) : MapTest m U O X D Z H E := by
  refine ⟨h.1,fun x hx => h.2.1 x (s hx),?_⟩
  intro x hx y hy xy
  obtain ⟨k,a⟩ := h.2.2 _ (s hx) y hy xy
  refine ⟨?_,fun z hz => a z (s hz)⟩
  have cut : Back U Y D x Z H y → Back U X D x Z H y := by
    rintro ⟨r,hr,f,b⟩
    refine ⟨r,hr,f,?_⟩
    intro w hw edge
    obtain ⟨z,_,e,t⟩ := b w hw edge
    exact ⟨z,(d.ends e).2,e,t⟩
  cases m
  · rfl
  · exact cut k
  · exact cut k

theorem MapTest.padTarget (fr : Frame U) (hy : Y ∈ U) (hz : Z ∈ U)
    (h : MapTest m U O Y D X H E) (s : X ⊆ Z) (t : Shape X H) :
    MapTest m U O Y D Z H E := by
  have old (x : ZFSet.{u}) (hx : x ∈ Y) (y : ZFSet.{u}) (yy : y ∈ Z)
      (xy : ZFSet.pair x y ∈ E) : y ∈ X := by
    obtain ⟨i,hi,e⟩ := h.2.1 x hx
    have eq := (h.1 _ (fr.down hy hx) _ (fr.down hz yy) _ (fr.down hy hx)
      _ (fr.down hz (s hi)) xy e).mp rfl
    exact eq.symm ▸ hi
  refine ⟨h.1,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,e⟩ := h.2.1 x hx
    exact ⟨i,s hi,e⟩
  intro x hx y yy xy
  obtain ⟨k,a⟩ := h.2.2 _ hx y (old x hx y yy xy) xy
  refine ⟨?_,fun z hs w hw e => a z hs w (old z hs w hw e) e⟩
  have fill : Back U Y D x X H y → Back U Y D x Z H y := by
    rintro ⟨r,hr,f,b⟩
    exact ⟨r,hr,f,fun w _ edge => b w (t.ends edge).2 edge⟩
  cases m
  · rfl
  · exact fill k
  · exact fill k

/-- Two internal tables. F stores edge sets and B stores optional
vertex supports. The empty support table means use the full roster. -/
def Support (U Y B j T : ZFSet.{u}) : Prop :=
  ZFSet.pair j T ∈ B ∨ (T = Y ∧ ∀ t ∈ U, ZFSet.pair j t ∉ B)

def SubCovers (m : Arrow) (U O Y K : ZFSet.{u}) : Prop :=
  ∃ F ∈ U, ∃ B ∈ U,
    (∀ j ∈ K, ∀ T ∈ U, ∀ T' ∈ U, ZFSet.pair j T ∈ B → ZFSet.pair j T' ∈ B → T = T') ∧
    (∀ e ∈ F, ∃ j ∈ K, ∃ T ∈ U, ∃ H ∈ U, e = ZFSet.pair j H ∧
      Support U Y B j T ∧ T ⊆ Y ∧ Legal m U O Y T H) ∧
    (∀ j ∈ K, ∀ H ∈ U, ∀ H' ∈ U, ZFSet.pair j H ∈ F → ZFSet.pair j H' ∈ F → H = H') ∧
    ∀ X ∈ U, X ⊆ Y → ∀ D ∈ U, Legal m U O Y X D →
      ∃ j ∈ K, ∃ T ∈ U, ∃ H ∈ U, ZFSet.pair j H ∈ F ∧ Support U Y B j T ∧ T ⊆ Y ∧
        Legal m U O Y T H ∧ ∃ E ∈ U, MapTest m U O X D T H E

theorem padding (fr : FiniteFrame U) (hy : Y ∈ U) :
    SubCovers m U O Y K ↔ RosterCovers m U O Y K := by
  constructor
  · rintro ⟨F,hf,B,_,_,rows,one,serve⟩
    refine ⟨F,hf,⟨?_,one⟩,?_⟩
    · intro e he
      obtain ⟨j,hj,T,_,H,hh,rfl,_,s,t⟩ := rows e he
      exact ⟨j,hj,H,hh,rfl,t.pad fr.empty s⟩
    · intro D hd d
      obtain ⟨j,hj,T,_,H,hh,e,_,sub,t,E,he,k⟩ := serve _ hy (fun _ h => h) D hd d
      exact ⟨j,hj,H,hh,e,E,he,k.padTarget fr.toFrame hy hy sub t.1⟩
  · rintro ⟨F,hf,fam,serve⟩
    have full (j : ZFSet.{u}) : Support U Y ∅ j Y := .inr ⟨rfl,fun _ _ => notMem_empty _⟩
    refine ⟨F,hf,∅,fr.empty,fun _ _ _ _ _ _ e => (notMem_empty _ e).elim,?_,fam.2,?_⟩
    · intro e he
      obtain ⟨j,hj,H,hh,rfl,t⟩ := fam.1 _ he
      exact ⟨j,hj,Y,hy,H,hh,rfl,full j,fun _ h => h,t⟩
    · intro X _ s D hd d
      obtain ⟨j,hj,H,hh,e,E,he,k⟩ := serve _ hd (d.pad fr.empty s)
      exact ⟨j,hj,Y,hy,H,hh,e,full j,fun _ h => h,(family_entry fam e).2.2,
        E,he,k.restrictSource s d.1⟩

/-- Partial families can be placed in a larger budget unchanged. -/
theorem larger (h : RosterCovers m U O Y K) (sub : K ⊆ J) :
    RosterCovers m U O Y J := by
  obtain ⟨F,hf,fam,serve⟩ := h
  refine ⟨F,hf,⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨j,hj,r⟩ := fam.1 e he
    exact ⟨j,sub hj,r⟩
  · intro j _ A ha B hb e
    exact fam.2 j (family_entry fam e).1 A ha B hb e
  · intro D hd d
    obtain ⟨j,hj,r⟩ := serve D hd d
    exact ⟨j,sub hj,r⟩

/-- A single replacement instance for relabelling slots. -/
def Images (U : ZFSet.{u}) : Prop :=
  ∀ K ∈ U, ∀ J ∈ U, ∀ R ∈ U, ∀ F ∈ U, ∃ T ∈ U, ∀ e ∈ U, e ∈ T ↔
    ∃ i ∈ K, ∃ j ∈ J, ∃ H ∈ U, ZFSet.pair i j ∈ R ∧ ZFSet.pair i H ∈ F ∧ e = ZFSet.pair j H

theorem recode (fr : Frame U) (images : Images U) (hk : K ∈ U) (hj : J ∈ U)
    (into : Into U K J) (h : RosterCovers m U O Y K) : RosterCovers m U O Y J := by
  obtain ⟨R,hr,inj,move⟩ := into
  obtain ⟨F,hf,fam,serve⟩ := h
  obtain ⟨T,ht,k⟩ := images _ hk _ hj _ hr _ hf
  refine ⟨T,ht,⟨?_,?_⟩,?_⟩
  · intro e he
    obtain ⟨i,_,j,hj',H,hh,_,f,rfl⟩ := (k _ (fr.down ht he)).mp he
    exact ⟨j,hj',H,hh,rfl,(family_entry fam f).2.2⟩
  · intro j j' A ha B hb ea eb
    obtain ⟨i,hi,_,_,_,_,p,f,e⟩ := (k _ (fr.down ht ea)).mp ea
    obtain ⟨t,ht',_,_,_,_,q,g,d⟩ := (k _ (fr.down ht eb)).mp eb
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp d
    obtain rfl := (inj _ (fr.down hk hi) _ (fr.down hj j') _ (fr.down hk ht')
      _ (fr.down hj j') p q).mpr rfl
    exact fam.2 _ hi _ ha _ hb f g
  · intro D hd d
    obtain ⟨i,hi,H,hh,f,e⟩ := serve D hd d
    obtain ⟨j,j',p⟩ := move i hi
    exact ⟨j,j',H,hh,(k _ (fr.pairs (fr.down hj j') hh)).mpr ⟨i,hi,j,j',H,hh,p,f,rfl⟩,e⟩

end IU1712.Code
end
