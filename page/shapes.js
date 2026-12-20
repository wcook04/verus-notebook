'use strict';
// Lines with rounded corners. The corner is React Flow's (xyflow, MIT, packages/system/src/utils/edges/smoothstep-edge.ts, getBend),
// changed to take any list of points.
function rounded(points, size) {
  const p = points.filter((a, i) => !i || Math.hypot(a[0] - points[i - 1][0], a[1] - points[i - 1][1]) > 0.5);
  if (p.length < 2) return '';
  const dist = (a, b) => Math.hypot(a[0] - b[0], a[1] - b[1]);
  const toward = (b, a, d) => { const n = dist(a, b) || 1; return [b[0] + (a[0] - b[0]) * d / n, b[1] + (a[1] - b[1]) * d / n]; };
  const f = q => `${q[0].toFixed(1)} ${q[1].toFixed(1)}`;
  const bend = (a, b, c) => {
    const d = Math.min(dist(a, b) / 2, dist(b, c) / 2, size);
    return [toward(b, a, d), b, toward(b, c, d)];
  };
  let s = `M ${f(p[0])}`;
  for (let i = 1; i < p.length - 1; i++) { const [x, y, z] = bend(p[i - 1], p[i], p[i + 1]); s += ` L ${f(x)} Q ${f(y)} ${f(z)}`; }
  return s + ` L ${f(p[p.length - 1])}`;
}
