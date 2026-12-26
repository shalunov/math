import IU844Second
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {w c H code o y K t s i : M}
set_option maxHeartbeats 14500000

theorem Cantor.maps (hc : Cantor w c) (zf : ZF M) (hw : Omega w)
    (ht : t ∈ᵐ c) : Maps t w w := by
  obtain ⟨b,⟨z,o,hz,so,sb⟩,hc⟩ := hc
  have mt := (hc t).1 ht
  have bw := zf.smem hw (zf.smem hw (zf.zmem hw hz) so) sb
  exact ⟨mt.1,fun a k ha app => zf.natSub hw bw k (mt.2 a k ha app)⟩

def Hits (w code K j : M) : Prop :=
  ∃ n s t, n ∈ᵐ w ∧ Maps s n w ∧ App code s j ∧ t ∈ᵐ K ∧ PrefixEq s t n

def DecodesCompact (w c code o y K : M) : Prop :=
  ∀ t, t ∈ᵐ K ↔ t ∈ᵐ c ∧ ∀ n, n ∈ᵐ w →
    ∃ s j, Maps s n w ∧ PrefixEq s t n ∧ App code s j ∧ App y j o

theorem Compact.realCode (hk : Compact w c K) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) (hh : Histories w H) (mc : Maps code H w) (inj : InjectiveGraph code)
    {z : M} (hz : EmptySet z) (so : Succ z o) :
    ∃ y, Maps y w w ∧ DecodesCompact w c code o y K := by
  have zw := zf.zmem hw hz
  have ow := zf.smem hw zw so
  have ne : ¬ o = z := fun e => zf.not_mem_self _ (e ▸ so.mem)
  let R := fun j a => (Hits w code K j ∧ a = o) ∨ (¬ Hits w code K j ∧ a = z)
  have dR : Internal₂ R := by
    intro α x y hx hy
    unfold R Hits
    repeat' first | apply FO.maps | apply FO.pref | in_step
  have tot : ∀ j, j ∈ᵐ w → ∃! a, R j a := by
    intro j _
    by_cases hit : Hits w code K j
    · exact ⟨o,.inl ⟨hit,rfl⟩,fun _ h => h.elim And.right (fun l => absurd hit l.1)⟩
    · exact ⟨z,.inr ⟨hit,rfl⟩,fun _ h => h.elim (fun l => absurd l.1 hit) And.right⟩
  obtain ⟨y,gy,ry⟩ := zf.graphOf R w dR tot
  have my : Maps y w w := by
    refine ⟨gy,?_⟩
    intro j a _ app
    rcases ((ry j a).1 app).2 with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ow
    · exact zw
  refine ⟨y,my,fun t => ⟨?_,?_⟩⟩
  · intro ht
    have tc := hk.1 t ht
    refine ⟨tc,?_⟩
    intro n hn
    obtain ⟨s,ms,eq⟩ := zf.initial (hc.maps zf hw tc) (zf.natSub hw hn)
    have sh := (hh s).2 ⟨n,hn,ms⟩
    obtain ⟨j,hj⟩ := mc.1.total sh
    refine ⟨s,j,ms,eq,hj,(ry j o).2 ⟨mc.2 s j sh hj,.inl ⟨?_,rfl⟩⟩⟩
    exact ⟨n,s,t,hn,ms,hj,ht,eq⟩
  · rintro ⟨tc,h⟩
    by_contra nt
    obtain ⟨n,hn,sep⟩ := hk.separates zf hw hc tc nt
    obtain ⟨s,j,ms,eq,cs,yo⟩ := h n hn
    have hit := (((ry j o).1 yo).2).resolve_right (fun h' => ne h'.2)
    obtain ⟨m,u,v,_,mu,cu,vk,eq'⟩ := hit.1
    obtain rfl := inj s u j cs cu
    obtain rfl := zf.extSub (ms.1.sameDomain mu.1) (mu.1.sameDomain ms.1)
    exact sep v vk (eq.symm.trans eq')

theorem DecodesCompact.unique {J : M} (p : DecodesCompact w c code o y K)
    (r : DecodesCompact w c code o y J) (zf : ZF M) : K = J :=
  zf.ext K J fun x => (p x).trans (r x).symm

namespace FO
variable {α : Type} {x y z : (α → M) → M}
theorem openSet (w c : M) (hx : TermD x) : PredD (fun v => OpenSet w c (x v)) := by
  unfold OpenSet Sub
  repeat' first | apply FO.pref | in_step

theorem covers (hx : TermD x) (hy : TermD y) :
    PredD (fun v => Covers (x v) (y v)) := by
  unfold Covers
  inside

theorem compact (w c : M) : Internal₁ (Compact w c) := by
  intro α x hx
  unfold Compact Sub
  repeat' first | apply FO.openSet | apply FO.covers | apply FO.equip | in_step

theorem decodes (w c code o : M) : Internal₂ (DecodesCompact w c code o) := by
  intro α x y hx hy
  unfold DecodesCompact
  repeat' first | apply FO.maps | apply FO.pref | in_step
end FO

/-- The choice is made on the actual codes for the compact sets. No choice
principle on arbitrary subsets of the quotient is used. -/
theorem AD.chooseCompact (ad : AD w) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) (hh : Histories w H) (mc : Maps code H w) (inj : InjectiveGraph code)
    {R : M → M → Prop} (dR : Internal₂ R)
    (existsK : ∀ i, i ∈ᵐ w → ∃ K, Compact w c K ∧ R i K) :
    ∃ f, Graph f w ∧ ∀ i K, App f i K → Compact w c K ∧ R i K := by
  obtain ⟨z,hz,zw⟩ := hw.1.1
  obtain ⟨o,so,_⟩ := hw.1.2 z zw
  let T := fun i y => ∃ K, DecodesCompact w c code o y K ∧ Compact w c K ∧ R i K
  have dt : Internal₂ T := by
    intro α a b ha hb
    unfold T
    repeat' first | apply FO.decodes | apply FO.compact | apply dR | in_step
  have tot : ∀ i, i ∈ᵐ w → ∃ y, Maps y w w ∧ T i y := by
    intro i hi
    obtain ⟨K,hK,rK⟩ := existsK i hi
    obtain ⟨y,my,dy⟩ := hK.realCode zf hw hc hh mc inj hz so
    exact ⟨y,my,K,dy,hK,rK⟩
  obtain ⟨g,hg,rg⟩ := ad.chooseReal zf hw dt tot
  let U := fun i K => ∃ y, App g i y ∧ DecodesCompact w c code o y K ∧ Compact w c K ∧ R i K
  have du : Internal₂ U := by
    intro α a b ha hb
    unfold U
    repeat' first | apply FO.decodes | apply FO.compact | apply dR | in_step
  have tu : ∀ i, i ∈ᵐ w → ∃! K, U i K := by
    intro i hi
    obtain ⟨y,hy⟩ := hg.total hi
    obtain ⟨K,dy,prop⟩ := (rg i y hy).2
    refine ⟨K,⟨y,hy,dy,prop⟩,?_⟩
    rintro J ⟨v,hv,dv,_⟩
    obtain rfl := hg.unique hy hv
    exact dv.unique dy zf
  obtain ⟨f,hf,rf⟩ := zf.graphOf U w du tu
  refine ⟨f,hf,?_⟩
  intro i K app
  obtain ⟨_,_,_,h⟩ := ((rf i K).1 app).2
  exact h

end IU844
