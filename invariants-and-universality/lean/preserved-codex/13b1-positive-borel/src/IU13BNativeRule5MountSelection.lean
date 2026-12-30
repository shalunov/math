import IU13BNativeRule5MountBook
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 12000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.RankClock
open IU13B2.Dyadic.InternalTree.Loom IU13B1.NativeProjection
namespace IU13B1.NativeGstar.Rule5Mount
variable {V : ZFCModel.{0}}

variable {b : GStarAtoms V} {Payload Marks rankX : V.obj} {d : Book V}

/-- A concrete selected transcript fixes the history object and every
raw input at every previous clock point. -/
theorem Mounted.prefix (m : Mounted V b Payload Marks rankX d)
    {n p raw : V.obj} (nw : V.mem n V.omega) (pm : V.Map p n d.Packets)
    (xm : V.Map raw V.omega b.X)
    (aligned : ∀ j, V.mem j n → ∀ r : GStarRound V, V.app p j = packet r → r.x = V.app raw j) :
    let hist := V.ordered n p
    V.mem hist d.H ∧ V.app d.Length hist = n ∧ V.app d.Tape hist = p ∧
      V.sub (V.app d.Inputs hist) raw := by
  intro hist
  have hh : V.mem hist d.H := (m.histories _).mpr ⟨n,p,nw,pm,rfl⟩
  obtain ⟨len,tape⟩ := ordered_inj (M:=V) (show V.ordered (V.app d.Length hist)
    (V.app d.Tape hist) = V.ordered n p from (m.decode _ hh).2.symm)
  refine ⟨hh,len,tape,?_⟩
  obtain ⟨_,_,_,xs,_,_,_,read⟩ := m.reads _ hh
  rw [len] at xs read
  rw [tape] at read
  intro z zin
  obtain ⟨j,jn,rfl⟩ := xs.1 _ zin
  obtain ⟨r,e,_⟩ := (history_packet_nominal m.packets _).mp (pm.2 _ jn).1
  rw [(read j jn r e).2.2.2.1,aligned j jn r e]
  exact (xm.2 _ (V.omega_ord.1 _ nw _ jn)).2

/-- An edge in the actual phase graph reads back a typed II round with
the requested pointer, word, arity and visible raw prefix. -/
theorem Mounted.typed (m : Mounted V b Payload Marks rankX d)
    {hist l k t u s : V.obj} (hh : V.mem hist d.H)
    (tm : V.Map t k V.omega) (sm : V.Map s k b.X)
    (sub : V.sub s (V.app d.Inputs hist))
    (stock : V.mem (IITriple V l t u) d.Moves)
    (edge : V.atPair d.A hist (IITriple V l t u)) :
    ∃ w x, let r : GStarRound V := ⟨V.app d.Length hist,l,k,t,u,w,x,s⟩
           V.atPair d.Ranked hist (packet r) ∧
           GStarII b r rankX (V.app d.Prev hist) (V.app d.Lens hist)
             (V.app d.Words hist) (V.app d.Subtypes hist) (V.app d.Inputs hist) := by
  obtain ⟨r,ranked,nEq,e,legal⟩ := (m.rows hist hh _ stock).mp edge
  obtain ⟨n',l',k',t',u',w,x,s'⟩ := r
  change n' = _ at nEq
  unfold IITriple at e
  obtain ⟨le,te⟩ := ordered_inj (M:=V) e
  obtain ⟨tt,uu⟩ := ordered_inj (M:=V) te
  change l = l' at le
  change t = t' at tt
  change u = u' at uu
  subst l' t' u' n'
  have tm' : V.Map t k' V.omega := legal.2.2.1
  have ke : k = k' := V.laws.ext _ _ fun i =>
    ⟨fun hi => (pair_domain tm' (tm.2 _ hi).2).1,fun hi => (pair_domain tm (tm'.2 _ hi).2).1⟩
  subst k'
  have sm' : V.Map s' k b.X := legal.2.2.2.2.2.2.2.1
  have xs := legal.2.2.2.2.2.2.1
  have se : s = s' := by
    apply V.map_ext sm sm'
    intro i hi
    exact (map_at xs (sub _ (sm.2 _ hi).2)).symm.trans (legal.2.2.2.2.2.2.2.2.1 i hi).2.symm
  subst s'
  exact ⟨w,x,ranked,legal⟩

/-- Decode the earlier subtype's actual realization entry. Only the
finite tuple stored in Real is required from the preceding round. -/
theorem old_realization
    {θ Tower T Sats Bound Codes Lang Pairs Real ν args Tree f β : V.obj}
    {r : GStarRound V}
    (tm : V.Map Tower (V.succ θ) T) (sat : V.Map Sats (V.succ θ) Bound)
    (lm : V.Map Lang b.types (V.power Codes)) (pm : V.Map Payload b.types (V.power Codes))
    (real : V.Rel b.types Pairs Real (NativeRule6RankRealized V V.omega Tower b.arity Lang Payload Sats))
    (edge : V.atPair Real r.w (V.ordered ν args))
    (old : NativeRule6Tuple V Tree f r.k β args) :
    ∃ g, V.mem ν (V.succ θ) ∧ V.Map g V.omega (V.app Tower ν) ∧
      typeTruth V (V.app Lang r.w) (V.app Sats ν) g (V.app Payload r.w) ∧
      NativeRule6Tuple V Tree f r.k β g := by
  obtain ⟨_,_,wt,ap,e⟩ := real.1 _ edge
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  obtain ⟨ν',High,q,C,B,S,g,t,eq,rank,_,_,lang,pay,sv,gm,am,extend,truth⟩ :=
    (real.2 _ _ wt ap).mp edge
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  refine ⟨g,(pair_domain tm rank).1,?_,?_,?_⟩
  · rwa [map_at tm rank]
  · rw [map_at lm lang,map_at sat sv,map_at pm pay]
    exact truth
  · have lift (j a) (e : V.atPair args j a) := extend j a (pair_domain am e).1 e
    exact ⟨lift _ _ old.1,fun _ _ j h => lift _ _ (old.2.1 _ _ j h),lift _ _ old.2.2⟩

end IU13B1.NativeGstar.Rule5Mount
