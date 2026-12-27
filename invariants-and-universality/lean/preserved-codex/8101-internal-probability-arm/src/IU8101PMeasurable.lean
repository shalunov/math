import IU8101PInner
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν E Z A' B G U V r : M.obj} {h : N M}

theorem witness_upgrade (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (a : Event (piChart M X Dm M.omega) A')
    (b : Event (piChart M X Dm M.omega) B) (n : read M ν B = M.empty)
    (u : ∀ x, ¬ M.mem x B → (M.mem x Z ↔ M.mem x A')) :
    ∃ L O, Witnesses M X Dm ν Z L O := by
  obtain ⟨L,O,l,o,k,T,t,j,w⟩ := inner_borel ad p s m (diff_event a b)
  refine ⟨L,O,l,o,fun i => ⟨(k i).1,fun x hx => ?_⟩,_,union_event b t,union_null p m.1 b t n j,?_⟩
  · obtain ⟨y,d⟩ := (clopenDiff_spec _ _ _).mp ((k i).2 _ hx)
    exact (u x d).mpr y
  intro x hx y
  rw [tapeUnion_spec,not_or] at y
  exact w _ ((clopenDiff_spec _ _ _).mpr ⟨(u _ y.1).mp hx,y.1⟩) y.2

theorem head_completed (ad : AD M) (c : CBER M X Dm C R E) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν) (erg : EventuallyErgodic M X Dm E μ h)
    (z : BlockInvariant M X E M.omega Z) (v : CompletedEvent (piChart M X Dm M.omega) ν Z r) :
    HeadRepresentation M X Dm E ν Z h := by
  obtain ⟨_,A,B,a,b,n,_,u⟩ := v
  obtain ⟨_,_,l⟩ := witness_upgrade ad c.codes s m a b n u
  have d (x) (k : ¬ M.mem x B) : M.mem x (ClopenDiff M (Part M X M.omega) Z) ↔
      M.mem x (ClopenDiff M (Part M X M.omega) A) := by rw [clopenDiff_spec,clopenDiff_spec,u x k]
  obtain ⟨_,_,w⟩ := witness_upgrade ad c.codes s m (diff_event (whole_event _ _ _) a) b n d
  exact recover ad c s m erg z l w

theorem prepend (b : SmallCylinder M X Dm E ν B) (g : Roster M X Dm E ν G)
    (t : ∀ x, M.mem x Z → avoid M G x → M.mem x B) : Covers M X Dm E ν Z := by
  let F := fun i : N M => if lo i = 0 then read M G (hi i).v else B
  have d : V (base M) (fun x => F (asN M x)) := by
    let k := Num.norm (V.root M)
    exact V.ite (k.lo.eq (Num.const _)) ((V.const G).rd k.hi.v) (V.const _)
  let W := tab M M.omega fun x => F (asN M x)
  have j (i : N M) : read M W i.v = F i := by unfold W;rw [(tab_spec _ d).2 _ i.ok,asN_v]
  refine ⟨W,⟨(tab_spec M.omega d).1,fun i => ?_⟩,fun x hx => ?_⟩
  · rw [j]
    unfold F
    split
    · exact g.2 _
    exact b
  by_contra no
  have v : avoid M G x := by
    intro i k
    apply no
    refine ⟨cp 0 i,?_⟩
    rw [j]; unfold F; rw [lo_cp,hi_cp,ite_eq_left rfl]
    exact k
  apply no
  refine ⟨cp (S 0) 0,?_⟩
  have ne : S (0 : N M) ≠ 0 := fun a => lt0 0 (by have e := next (0 : N M);rwa [a] at e)
  rw [j]; unfold F; rw [lo_cp,ite_eq_right ne]
  exact t x hx v

theorem cover_null (ad : AD M) (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (m : ProductLaw M X Dm μ M.omega ν)
    (v : CompletedEvent (piChart M X Dm M.omega) ν Z M.empty)
    (k : HeadRepresentation M X Dm E ν Z h) : Covers M X Dm E ν Z := by
  obtain ⟨a,A,B,y,b,n,e,u⟩ := v
  obtain ⟨H,L,w,d,g,f⟩ := k
  obtain ⟨T,t,l,j⟩ := roster_null ad p s m g
  let I := initial M h.v
  let Y := cylinder M X I (pullQ M X E I H)
  have q' : Event (piChart M X Dm M.omega) Y := cylinder_event (prefix_sub h) d
  have eq (x) (hx : M.mem x (Part M X M.omega)) (r : avoid M L x) : M.mem x Z ↔ M.mem x Y := by
    unfold Y; rw [f x hx r,cylinder,back_spec (rest_internal _ _),pullQ_spec,and_iff_right hx,
      and_iff_right (rest_mem (prefix_sub h) hx),q_rest (prefix_sub h)]
  have i : M.sub Y (TapeUnion M (TapeUnion M A B) T) := by
    intro x hx
    rw [tapeUnion_spec,tapeUnion_spec]
    by_cases z : M.mem x T
    · exact .inr z
    have r : avoid M L x := fun k v' => z ((j _).mpr ⟨k,v'⟩)
    by_cases o : M.mem x B
    · exact .inl (.inr o)
    exact .inl (.inl ((u _ o).mp ((eq x (q'.1 _ hx) r).mpr hx)))
  have z := pi_null_sub p (fun _ x => x) m.1 q' (union_event (union_event y b) t) i
    (union_null p m.1 (union_event y b) t (union_null p m.1 y b e n) l)
  exact prepend (B:=Y) ⟨⟨h,H,w,d,rfl⟩,q',z⟩ g (fun x hx r => (eq x (a _ hx) r).mp hx)

end IU8101.FO.Probability
