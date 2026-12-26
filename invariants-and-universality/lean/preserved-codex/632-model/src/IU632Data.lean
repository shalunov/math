import IU632Model
import IU632TraceP
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

theorem inductive_iff (M : Model.{u}) (s : M.obj) :
    inductiveSet M.mem s ↔ M.inductiveSet s := by
  have succ (x t : M.obj) : M.mem t (M.succ x) ↔ M.mem t x ∨ t = x := by
    unfold Sets.succ Sets.singleton
    simp only [M.union_spec, M.pair_spec]
    constructor
    · rintro ⟨a,rfl|rfl,h⟩
      · exact .inl h
      · exact .inr (((M.pair_spec _ _ _).mp h).elim id id)
    · rintro (h|rfl)
      · exact ⟨_,.inl rfl,h⟩
      · exact ⟨_,.inr rfl,(M.pair_spec _ _ _).mpr (.inl rfl)⟩
  constructor
  · rintro ⟨⟨z,hz,he⟩,hs⟩
    obtain rfl : z = M.empty := M.ext _ _ fun t => ⟨fun h => (he _ h).elim,
      fun h => (M.empty_spec _ h).elim⟩
    refine ⟨hz,fun a ha => ?_⟩
    obtain ⟨b,hb,h⟩ := hs a ha
    have e : b = M.succ a := M.ext _ _ fun t => (h t).trans (succ a t).symm
    exact e ▸ hb
  · exact fun h => ⟨⟨_,h.1,M.empty_spec⟩, fun a ha => ⟨_,h.2 a ha,succ a⟩⟩

theorem model_data (M : Model.{u}) : data M.mem M.omega (cantor M) (quot M) := by
  refine ⟨⟨(inductive_iff M _).mpr M.infinity.1,
    fun s h => M.infinity.2 s ((inductive_iff M _).mp h)⟩, M.power_spec M.omega, ?_⟩
  intro a
  rw [mem_quot]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_, (M.power_spec _ _).mpr x.sub, mem_cls x⟩
  · rintro ⟨x,hx,h⟩
    let y : Real M := ⟨x,(M.power_spec _ _).mp hx⟩
    exact ⟨y, M.ext _ _ fun t => (h t).trans (mem_cls y t).symm⟩

theorem cls_self (x : Real M) : M.mem x.v (cls x) := (mem_cls x _).mpr
  ⟨(M.power_spec _ _).mpr x.sub, M.empty, M.infinity.1.1, fun _ _ _ => Iff.rfl⟩

theorem bits_iff (r s : Real M) (i : N M) :
    bit r i = bit s i ↔ (M.mem i.v r.v ↔ M.mem i.v s.v) := by
  unfold bit
  by_cases h : M.mem i.v r.v <;> by_cases k : M.mem i.v s.v <;>
    simp [h,k,nz,Ne.symm nz]

theorem cls_eq (x y : Real M) : cls x = cls y ↔ E0 x y := by
  constructor
  · intro h
    have e := cls_self y
    rw [← h,mem_cls] at e
    obtain ⟨_,n,hn,hh⟩ := e
    exact ⟨⟨n,hn⟩, fun i hi => (bits_iff x y i).mpr (hh i.v i.ok (nlt hi))⟩
  · rintro ⟨n,hn⟩
    have inc (r s : Real M) (he : ∀ i, n ≤ i → bit r i = bit s i) : M.sub (cls r) (cls s) := by
      intro z hz
      obtain ⟨hc,m,hm,hh⟩ := (mem_cls r z).mp hz
      let b : N M := ⟨m,hm⟩
      refine (mem_cls s z).mpr ⟨hc,(plus n b).v,(plus n b).ok,?_⟩
      intro i hi e
      let j : N M := ⟨i,hi⟩
      have hi' := (total (plus n b) j).resolve_right e
      exact ((bits_iff r s j).mp (he j (ll (leP _ _) hi'))).symm.trans
        (hh i hi (nlt (ll (leQ _ _) hi')))
    exact M.ext _ _ fun z => ⟨inc x y hn z,inc y x (fun i h => (hn i h).symm) z⟩
end InvariantsUniversality.Chapter6.InternalJ

