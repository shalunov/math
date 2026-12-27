import IU13BLzIntervalsOrder

/-! The affine map of slope c − a from [0,1] onto [a,c] in the
internal ordered field. Its inverse is an internal continuous map. -/
namespace IU13B.ModelBT.Line.Intervals
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}} {L : Line M} {t r u a c d I J f : M.obj}

theorem affine_map (l : L.Valid) (ha : M.mem a L.X) (hd : M.mem d L.X) :
    ∃ F, M.Map F L.X L.X ∧ ∀ x, M.mem x L.X → M.app F x = L.add (L.mul d x) a := by
  obtain ⟨P,p,add,mul,_⟩ := l.tables
  obtain ⟨R,h⟩ := M.relate L.X L.X (push a (push d (push L.plus (M.env L.times))))
    (fun s => ∃ v y w, v = M.ordered (s 3) (s 0) ∧ M.atPair (s 5) v y ∧
      w = M.ordered y (s 2) ∧ M.atPair (s 4) w (s 1)) (by int16410)
  change M.Rel L.X L.X R (fun x z => ∃ v y w, v = M.ordered d x ∧ M.atPair L.times v y ∧
    w = M.ordered y a ∧ M.atPair L.plus w z) at h
  obtain ⟨F,m,u'⟩ := select h fun x hx => ⟨_,add_in l (mul_in l hd hx) ha,_,_,_,rfl,
    (mul.2 _ ((p _).mpr ⟨_,_,hd,hx,rfl⟩)).2,rfl,
    (add.2 _ ((p _).mpr ⟨_,_,mul_in l hd hx,ha,rfl⟩)).2⟩
  refine ⟨F,m,fun x hx => ?_⟩
  obtain ⟨_,y,_,rfl,v,rfl,w⟩ := u' x hx
  have e : L.mul d x = y := map_at mul v
  rw [e]
  exact (map_at add w).symm

theorem affine_onto (l : L.Valid) (ha : M.mem a L.X) (hd : L.lt L.z d)
    (p : ∀ x, M.mem x L.X → M.app f x = L.add (L.mul d x) a) :
    M.Onto f L.X L.X := by
  obtain ⟨w,hw,e⟩ := pos_inv l hd
  obtain ⟨n,hn,m⟩ := l.neg _ ha
  have hd' := (less l hd).2
  have hw' := (less l hw).2
  intro y hy
  have k := add_in l hy hn
  have h := mul_in l hw' k
  refine ⟨_,h,?_⟩
  rw [p _ h,← l.mul_assoc _ _ _ hd' hw' k,e,l.mul_comm _ _ l.one k,l.mul_one _ k,
    l.add_assoc _ _ _ hy hn ha,l.add_comm _ _ hn ha,m,l.add_zero _ hy]

theorem maps_interval {p q : M.obj} (m : M.Map f L.X L.X)
    (h : Increasing M L f) (ha : M.mem a L.X) (hc : M.mem c L.X)
    (s : Segment M L.X L.order a c I) (w : Segment M L.X L.order p q J)
    (u' : M.app f a = p) (v : M.app f c = q) :
    ∀ x, M.mem x I → M.mem (M.app f x) J := by
  intro x hx
  obtain ⟨k,y,z⟩ := (s _).mp hx
  refine (w _).mpr ⟨(m.2 _ k).1,?_,?_⟩
  · rw [←u']
    exact y.elim (fun e => .inl (congrArg _ e)) fun e => .inr (h _ _ ha k e)
  · rw [←v]
    exact z.elim (fun e => .inl (congrArg _ e)) fun e => .inr (h _ _ k hc e)

def Affine (M : ZFCModel.{u}) (L : Line M) (a c I i : M.obj) : Prop :=
  ∃ d, L.lt L.z d ∧ L.add a d = c ∧
    ∀ x, M.mem x I → M.app i x = L.add (L.mul d x) a

theorem affine_homeo (l : L.Valid) (top : ∀ U, M.mem U t ↔ L.Open U)
    (h : L.lt a c) (s : Segment M L.X L.order L.z L.o I)
    (w : Segment M L.X L.order a c J) (si : Subspace M I t r) (sj : Subspace M J t u) :
    ∃ i j, Homeo M I r J u i j ∧ Affine M L a c I i := by
  obtain ⟨ha,hc⟩ := less l h
  obtain ⟨e,he,eq⟩ := gap l h
  have m := (less l he).2
  obtain ⟨F,v,p⟩ := affine_map l ha m
  have inc : Increasing M L F := by
    intro x y hx hy q
    rw [p _ hx,p _ hy]
    exact add_shift l (scale l q he) ha
  obtain ⟨G,H,dec⟩ := increasing_homeo l top v inc (affine_onto l ha he p)
  have left : M.app F L.z = a := by rw [p _ l.zero,zero_mul l m,zero_add l ha]
  have right : M.app F L.o = c := by
    rw [p _ l.one,l.mul_one _ m,l.add_comm _ _ m ha,eq]
  have k := maps_interval v inc l.zero l.one s w left right
  have z := maps_interval H.rev.1 dec ha hc w s
    (by rw [← left,H.left _ l.zero]) (by rw [← right,H.left _ l.one])
  obtain ⟨i,j,home,read⟩ := restrict_homeo H si sj
    (fun _ q => ((s _).mp q).1) (fun _ q => ((w _).mp q).1) k z
  exact ⟨i,j,home,e,he,eq,fun x hx => (read _ hx).trans (p _ ((s _).mp hx).1)⟩

end IU13B.ModelBT.Line.Intervals
