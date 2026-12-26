import IU633Model
open IU16410 IU823FO IU823FO.Machine Classical
noncomputable section
namespace IU633FO
universe u
variable {M : Model.{u}}

theorem succMem {i : N M} {x : M.obj} : M.mem x (S i).v ↔ M.mem x i.v ∨ x = i.v := by
  change M.mem x (M.sUnion (M.pair i.v (M.pair i.v i.v))) ↔ _
  simp only [M.union_spec, M.pair_spec]
  constructor
  · rintro ⟨_,rfl|rfl,h⟩
    · exact .inl h
    · exact .inr (((M.pair_spec _ _ _).mp h).elim id id)
  · rintro (e|e)
    · exact ⟨_,.inl rfl,e⟩
    · exact ⟨_,.inr rfl,(M.pair_spec _ _ _).mpr (.inl e)⟩

theorem below {i : N M} {x : M.obj} (h : M.mem x i.v) : M.mem x M.omega := by
  apply D.ind (r:=fun n => M.mem x n.v → M.mem x M.omega) _ _ _ i h
  · fo
  · exact fun b => (M.empty_spec _ b).elim
  · intro n ih b
    rcases succMem.mp b with k|rfl
    · exact ih k
    · exact n.ok

theorem omegaLimit (M : Model.{u}) : (model M).limit M.omega := by
  refine ⟨⟨?_,?_⟩,⟨M.empty,M.infinity.1.1⟩,?_⟩
  · intro x h
    let i : N M := ⟨x,h⟩
    refine ⟨fun _ e => below (i:=i) e,?_⟩
    intro y hy z hz
    let j : N M := ⟨y,below (i:=i) hy⟩
    exact trans (a:=⟨z,below (i:=j) hz⟩) (b:=j) (c:=i) hz hy
  · rintro X hx ⟨a,ha⟩
    obtain ⟨b,hb,u⟩ := M.foundation X (fun e => M.empty_spec a (e ▸ ha))
    refine ⟨b,hb,fun y hy => ?_⟩
    have k := (total (M:=M) ⟨b,hx b hb⟩ ⟨y,hx y hy⟩).resolve_right (fun e => u _ e hy)
    exact Or.imp_left (congrArg N.v) k
  · intro x hx
    let n : N M := ⟨x,hx⟩
    exact ⟨_,(S n).ok,next n⟩

theorem omegaFirst (M : Model.{u}) (n : M.obj) (h : M.mem n M.omega) :
    ¬ (model M).limit n := by
  intro k
  rcases casesN (M:=M) ⟨n,h⟩ with e | ⟨i,e⟩
  · obtain ⟨x,hx⟩ := k.2.1
    have eq : n = M.empty := congrArg N.v e
    exact M.empty_spec x (eq ▸ hx)
  · have eq : n = (S i).v := congrArg N.v e
    rw [eq] at k
    obtain ⟨y,hy,l⟩ := k.2.2 i.v (next i)
    rcases succMem.mp hy with a|a
    · exact M_asym i.v y l a
    · subst y; exact ir i l
  where
    M_asym := (model M).asym

theorem oneEq (M : Model.{u}) : (1 : N M).v = M.pair M.empty M.empty := by
  apply M.ext
  intro x
  change M.mem x (S (0 : N M)).v ↔ _
  rw [succMem, M.pair_spec]
  exact ⟨fun e => .inl (e.resolve_left (M.empty_spec _)),fun e => .inr (e.elim id id)⟩

end IU633FO
