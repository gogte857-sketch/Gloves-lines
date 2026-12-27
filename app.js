"use strict";
const tg = window.Telegram && Telegram.WebApp;
if (tg) { tg.ready(); tg.expand(); tg.disableVerticalSwipes?.(); tg.setBackgroundColor?.("#040203"); }
const $ = id => document.getElementById(id), cv = $("c");
const gl = cv.getContext("webgl", {antialias: false});
const clamp = (x, a = 0, b = 1) => x < a ? a : x > b ? b : x;
const ss = (a, b, x) => { x = clamp((x - a) / (b - a)); return x * x * (3 - 2 * x); };
const HALF = 1920 / 1080 / 2, UX = 5 / 1080, UY = 8 / 1080, ROOTY = HALF - 1.84;
const CLOSED = [22, 15, 7, -4, -18, -38];
const RAMPS = [" .,:;~", ".,:;+*#", ".,:;+*", ".:+*", ".:;+*", ".:+*", ".+*", "=+*"];
const CHARS = [...new Set(" " + RAMPS.join(""))].sort();
const RI = RAMPS.map(r => [...r].map(c => CHARS.indexOf(c)));
const KG = [.22, .65, .5, .55, .45, .2, 2.2, .5];
let M, F, W, H, N, light, grp, kind, emit, half, wide, tmp, glow, cells, count, zb, top, part, smoke, smokeL;
let t0 = 0, last = 0, raf = 0, slow = 0, tick = 0, low = (navigator.hardwareConcurrency || 8) <= 4, sway = 0, now = 0;
const arr = r => F.subarray(r[0], r[0] + r[1]);

function cellOf(x, y) {
  const h = y - ROOTY;
  x += sway * h * Math.sin(now * .8 + y * 2.2);
  const c = Math.floor((.5 + x) / UX), r = Math.floor((HALF - y) / UY);
  return c >= 0 && c < W && r >= 0 && r < H ? r * W + c : -1;
}
function splat(i, r, g, b, group) {
  light[i * 3] += r; light[i * 3 + 1] += g; light[i * 3 + 2] += b;
  grp[group * N + i] += .3 * r + .59 * g + .11 * b;
}
function cloud(pos, paint, group, gain) {
  for (let j = 0; j < pos.length; j += 3) {
    const i = cellOf(pos[j], pos[j + 1]);
    if (i >= 0) splat(i, paint[j] * gain, paint[j + 1] * gain, paint[j + 2] * gain, group);
  }
}

// Раскрытие: меняется кривизна каждого лепестка, а не масштаб.
function lily(L, open, sparkOut) {
  const d = L.data, m = L.m, o = L.o, T = L.tab;
  for (let p = 0; p < 6; p++) {
    const sepal = p & 1, q = clamp(open * 1.3 - (sepal ? 0 : .18) - p * .02);
    let r = .05, h = 0;
    for (let k = 0; k <= 240; k++) {
      const s = k / 240, u = s * 5, a = Math.min(4, u | 0), f = u - a;
      const lerp = v => v[a] + (v[a + 1] - v[a]) * f;
      const e = ss(0, 1, q * 1.35 - (1 - s) * .35);
      const th = (lerp(CLOSED) * (1 - e) + lerp(M.profile[sepal]) * e) * Math.PI / 180;
      const sin = Math.sin(th), cos = Math.cos(th), j = (p * 241 + k) * 4;
      r += sin / 240; h += cos / 240;
      T[j] = sin; T[j + 1] = cos; T[j + 2] = r; T[j + 3] = h;
    }
    L.q[p] = ss(0, 1, q);
  }
  const P = d.pet, C = d.paint, pos = L.pos;
  for (let n = 0, j = 0, c = 0; j < P.length; n++, j += 6, c += 3) {
    const p = P[j + 2], k = (p * 241 + P[j + 1]) * 4, q = L.q[p];
    const lift = P[j + 4] * (.35 + .65 * q), across = P[j + 3] * (.55 + .45 * q);
    const rad = T[k + 2] - lift * T[k + 1], hei = T[k + 3] + lift * T[k];
    const cs = L.cs[p], sn = L.sn[p];
    const x = (rad * cs - across * sn) * L.size, y = hei * L.size, z = (rad * sn + across * cs) * L.size;
    const X = x * m[0][0] + y * m[1][0] + z * m[2][0] + o[0];
    const Y = x * m[0][1] + y * m[1][1] + z * m[2][1] + o[1];
    pos[n * 2] = X; pos[n * 2 + 1] = Y;
    const i = cellOf(X, Y), g = (.55 + .45 * q) * (.8 + .2 * open);
    if (i >= 0) splat(i, C[c] * g, C[c + 1] * g, C[c + 2] * g, 1);
  }
  const grow = .25 + .75 * ss(.3, 1, open), vis = ss(.3, .75, open);
  for (let j = 0; j < d.lpos.length; j += 3) {
    const i = cellOf(o[0] + d.lpos[j] * grow, o[1] + d.lpos[j + 1] * grow);
    if (i >= 0) splat(i, d.lpaint[j] * vis, d.lpaint[j + 1] * vis, d.lpaint[j + 2] * vis, 3);
  }
  for (const n of d.spark) sparkOut.push(pos[n * 2], pos[n * 2 + 1]);
}
function anthers(L, open) {
  const d = L.data, grow = .25 + .75 * ss(.3, 1, open), vis = ss(.3, .75, open);
  count.fill(0); zb.fill(-1e9);
  const used = [];
  for (let n = 0, j = 0; j < d.apos.length; n++, j += 3) {
    const i = cellOf(L.o[0] + d.apos[j] * grow, L.o[1] + d.apos[j + 1] * grow);
    if (i < 0) continue;
    if (!count[i]++) used.push(i);
    if (d.apos[j + 2] > zb[i]) { zb[i] = d.apos[j + 2]; top[i] = j; part[i] = d.akind[n]; }
  }
  for (const i of used) {
    const j = top[i], k = part[i], soft = k === 4 || k === 5;
    const a = vis * (soft ? .9 * clamp(count[i] / L.p70, .3, 1) : 1);
    const under = .3 * cells[i * 4] + .59 * cells[i * 4 + 1] + .11 * cells[i * 4 + 2];
    const own = .3 * d.acol[j] + .59 * d.acol[j + 1] + .11 * d.acol[j + 2];
    const up = k === 4 ? clamp(.6 * under / Math.max(own, 1), 1, 2.2) : 1;
    for (let c = 0; c < 3; c++) cells[i * 4 + c] += a * (Math.min(255, d.acol[j + c] * up) - cells[i * 4 + c]);
    if (a > .35) kind[i] = k;
  }
}
function star(x, y, v) {
  const i = cellOf(x, y);
  if (i < 0 || v <= .05) return;
  const c = i % W, r = i / W | 0;
  const dot = (dx, dy, w) => {
    const X = c + dx, Y = r + dy, s = 252 * w * v, n = (Y * W + X) * 4;
    if (X < 0 || X >= W || Y < 0 || Y >= H || s <= .3 * cells[n] + .59 * cells[n + 1] + .11 * cells[n + 2]) return;
    cells[n] = cells[n + 1] = cells[n + 2] = s; kind[n / 4] = 6;
  };
  dot(0, 0, 1);
  for (let k = 1; k <= 2; k++) { const w = .7 ** k; dot(k, 0, w); dot(-k, 0, w); dot(0, k, w); dot(0, -k, w); }
}
function blur(a, w, h, rad) {
  const pass = (src, dst, len, lines, step, line) => {
    for (let l = 0; l < lines; l++) for (let c = 0; c < 3; c++) {
      const b = l * line + c; let sum = 0;
      for (let i = 0; i < rad && i < len; i++) sum += src[b + i * step];
      for (let i = 0; i < len; i++) {
        if (i + rad < len) sum += src[b + (i + rad) * step];
        if (i - rad - 1 >= 0) sum -= src[b + (i - rad - 1) * step];
        dst[b + i * step] = sum / (2 * rad + 1);
      }
    }
  };
  pass(a, tmp, w, h, 3, w * 3); pass(tmp, a, h, w, w * 3, 3);
}
// Дым: два потока поднимаются и плавно сменяют друг друга.
function drift(t) {
  for (let f = 0; f < 2; f++) {
    const ph = (t / 9 + f * .5) % 1, w = 1 - Math.abs(2 * ph - 1), rise = (ph - .5) * 34;
    for (let y = 0; y < H; y++) {
      const dx = Math.round(5 * Math.sin(y * .045 + t * .5 + f * 3));
      const sy = clamp(Math.round(y + rise), 0, H - 1) * W;
      for (let x = 0; x < W; x++) {
        const s = (sy + clamp(x + dx, 0, W - 1)) * 3, d = (y * W + x) * 3;
        for (let c = 0; c < 3; c++) smokeL[d + c] = (f ? smokeL[d + c] : 0) + smoke[s + c] * w;
      }
    }
  }
}

function frame(ms) {
  raf = requestAnimationFrame(frame);
  if (ms - last < (low ? 32 : 15)) return;
  last = ms; t0 ||= ms;
  const start = performance.now(), t = now = (ms - t0) / 1000;
  const bloom = clamp((t - 1) / 9), power = .6 + .4 * ss(0, 11, t);
  sway = .012;
  const odd = tick++ & 1;
  if (!odd) drift(t);   // дым и ореол обновляются по очереди, через кадр
  light.set(smokeL); grp.fill(0);
  for (let i = 0; i < N; i++) grp[i] = .3 * smokeL[i * 3] + .59 * smokeL[i * 3 + 1] + .11 * smokeL[i * 3 + 2];
  cloud(arr(M.gpos), arr(M.gpaint), 2, power * (1 + .08 * Math.sin(t * 1.7)));
  cloud(arr(M.bpos), arr(M.bpaint), 1, power);
  const sparks = [];
  M.lilies.forEach((L, i) => lily(L, clamp(bloom * 1.15 - i * .15), sparks));
  for (let i = 0; i < N; i++) {
    let k = 0;
    for (let g = 1; g < 4; g++) if (grp[g * N + i] > grp[k * N + i]) k = g;
    kind[i] = k;
  }
  half.set(light); blur(half, W, H, 1);
  for (let i = 0; i < N; i++) {
    const n = i * 3;
    const r = light[n] + .6 * (half[n] - light[n]), g = light[n + 1] + .6 * (half[n + 1] - light[n + 1]), b = light[n + 2] + .6 * (half[n + 2] - light[n + 2]);
    const l = .3 * r + .59 * g + .11 * b, shown = 255 * (1 - Math.exp(-l / 255));
    const s = shown / Math.max(l, .001), w = .85 * ss(520, 1800, l);
    cells[i * 4] = r * s + (shown - r * s) * w;
    cells[i * 4 + 1] = g * s + (shown - g * s) * w;
    cells[i * 4 + 2] = b * s + (shown - b * s) * w;
  }
  M.lilies.forEach((L, i) => anthers(L, clamp(bloom * 1.15 - i * .15)));
  const twinkle = ss(.3, 1, bloom), step = low ? 4 : 2;
  for (let i = 0; i < sparks.length; i += step) star(sparks[i], sparks[i + 1], twinkle * ss(.6, 1, .5 + .5 * Math.sin(i * 2.4 + t * 2)));
  const G = arr(M.glit);
  for (let i = 0, n = 0; i < G.length; i += low ? 6 : 3, n++)
    star(G[i] + .02 * Math.sin(t * .6 + n), G[i + 1] + .03 * Math.sin(t * .4 + n * 1.7), power * ss(.55, 1, .5 + .5 * Math.sin(n * 4.1 + t * 1.6)));

  let letters = 0;
  for (let i = 0; i < N; i++) {
    const n = i * 4, k = kind[i];
    const r = Math.min(255, cells[n] * 1.1), g = Math.min(255, cells[n + 1] * 1.1), b = Math.min(255, cells[n + 2] * 1.1);
    const l = .3 * r + .59 * g + .11 * b, ramp = RI[k];
    const base = (.3 * cells[n] + .59 * cells[n + 1] + .11 * cells[n + 2]) / 255, e = KG[k] * power;
    emit[i * 3] = (cells[n] * .55 + 255 * base * .45) * e;
    emit[i * 3 + 1] = (cells[n + 1] * .55 + 105 * base * .45) * e;
    emit[i * 3 + 2] = (cells[n + 2] * .55 + 170 * base * .45) * e;
    cells[n] = r; cells[n + 1] = g; cells[n + 2] = b;
    cells[n + 3] = l < 7 ? 0 : ramp[Math.min(ramp.length - 1, l / 255 * ramp.length | 0)];
    if (cells[n + 3]) letters++;
  }
  if (!odd) {
  const hw = W / 2, hh = H / 2;
  for (let y = 0; y < hh; y++) for (let x = 0; x < hw; x++) for (let c = 0; c < 3; c++) {
    const n = (y * 2 * W + x * 2) * 3 + c;
    half[(y * hw + x) * 3 + c] = (emit[n] + emit[n + 3] + emit[n + W * 3] + emit[n + W * 3 + 3]) / 4;
  }
  wide.set(half.subarray(0, hw * hh * 3));
  for (const [a, w, h, rad] of [[emit, W, H, 2], [half, hw, hh, 3], [wide, hw, hh, 11]]) { blur(a, w, h, rad); blur(a, w, h, rad); }
  for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
    const n = (y * W + x) * 4, m = ((y >> 1) * hw + (x >> 1)) * 3;
    for (let c = 0; c < 3; c++) glow[n + c] = [4, 2, 3][c] + .4 * emit[(y * W + x) * 3 + c] + .36 * half[m + c] + .24 * wide[m + c];
    glow[n + 3] = 255;
  }
  upload(1, glow);
  }
  upload(0, cells);
  gl.drawArrays(gl.TRIANGLES, 0, 3);
  $("stat").textContent = `bloom ${Math.round(bloom * 100)}%  glow ${Math.round(power * 100)}%  letters ${letters}`;
  slow = performance.now() - start > 28 ? slow + 1 : Math.max(0, slow - 1);
  if (slow > 40 && !low) { low = true; resize(); }
}

const tex = [];
function upload(unit, data) {
  gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, tex[unit]);
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, W, H, 0, gl.RGBA, gl.UNSIGNED_BYTE, new Uint8Array(data.buffer));
}
function initGL() {
  const prog = gl.createProgram();
  for (const [type, src] of [
    [gl.VERTEX_SHADER, "attribute vec2 p;varying vec2 u;void main(){u=vec2(p.x+1.,1.-p.y)*.5;gl_Position=vec4(p,0,1);}"],
    [gl.FRAGMENT_SHADER, `precision mediump float;varying vec2 u;uniform sampler2D c,g,a;uniform vec2 s;uniform float n;
void main(){vec4 v=texture2D(c,u);vec2 f=fract(u*s);float i=floor(v.a*255.+.5);
float ink=texture2D(a,vec2((i+f.x)/n,f.y)).r;gl_FragColor=vec4(max(texture2D(g,u).rgb,v.rgb*ink),1);}`]]) {
    const sh = gl.createShader(type); gl.shaderSource(sh, src); gl.compileShader(sh); gl.attachShader(prog, sh);
  }
  gl.linkProgram(prog); gl.useProgram(prog);
  gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
  gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
  const at = document.createElement("canvas"), x = at.getContext("2d");
  at.width = CHARS.length * 10; at.height = 16;
  x.fillStyle = "#000"; x.fillRect(0, 0, at.width, 16);
  x.font = "bold 16px Consolas, Menlo, monospace"; x.textAlign = "center"; x.textBaseline = "middle";
  CHARS.forEach((ch, i) => {
    if (ch === " ") return;
    x.fillStyle = "rgb(115,115,115)"; x.fillRect(i * 10, 0, 10, 16);
    x.fillStyle = "#fff"; x.fillText(ch, i * 10 + 5, 8);
  });
  [W, W, 0].forEach((_, u) => {
    gl.activeTexture(gl.TEXTURE0 + u); tex[u] = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, tex[u]);
    const filter = u ? gl.LINEAR : gl.NEAREST;
    for (const [k, v] of [[gl.TEXTURE_MIN_FILTER, filter], [gl.TEXTURE_MAG_FILTER, filter], [gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE], [gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE]]) gl.texParameteri(gl.TEXTURE_2D, k, v);
  });
  gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA, gl.RGBA, gl.UNSIGNED_BYTE, at);
  ["c", "g", "a"].forEach((name, u) => gl.uniform1i(gl.getUniformLocation(prog, name), u));
  gl.uniform2f(gl.getUniformLocation(prog, "s"), W, H);
  gl.uniform1f(gl.getUniformLocation(prog, "n"), CHARS.length);
}
function resize() {
  const box = $("stage").getBoundingClientRect(), w = Math.min(box.width, box.height * 9 / 16);
  cv.style.width = w + "px"; cv.style.height = w * 16 / 9 + "px";
  cv.width = Math.min(1080, Math.round(w * Math.min(devicePixelRatio, low ? 1.5 : 2)));
  cv.height = Math.round(cv.width * 16 / 9);
  gl.viewport(0, 0, cv.width, cv.height);
}

async function main() {
  const res = await fetch("scene.bin");
  if (!res.ok || !gl) throw new Error("scene.bin / WebGL");
  const buf = await res.arrayBuffer(), len = new DataView(buf).getUint32(0, true);
  M = JSON.parse(new TextDecoder().decode(new Uint8Array(buf, 4, len)));
  F = new Float32Array(buf, 4 + len);
  W = M.cols; H = M.rows; N = W * H;
  light = new Float32Array(N * 3); smokeL = new Float32Array(N * 3); smoke = arr(M.smoke);
  grp = new Float32Array(N * 4); emit = new Float32Array(N * 3); half = new Float32Array(N * 3);
  wide = new Float32Array(N * 3 / 4); tmp = new Float32Array(N * 3); zb = new Float32Array(N);
  count = new Uint16Array(N); top = new Int32Array(N); part = new Uint8Array(N); kind = new Uint8Array(N);
  cells = new Uint8ClampedArray(N * 4); glow = new Uint8ClampedArray(N * 4);
  for (const L of M.lilies) {
    L.data = {};
    for (const k of ["pet", "paint", "lpos", "lpaint", "apos", "acol", "akind", "spark"]) L.data[k] = arr(L[k]);
    const phi = arr(L.phi);
    L.cs = phi.map(Math.cos); L.sn = phi.map(Math.sin);
    L.tab = new Float32Array(6 * 241 * 4); L.q = [];
    L.pos = new Float32Array(L.data.pet.length / 3);
  }
  initGL(); resize();
  addEventListener("resize", resize); tg?.onEvent("viewportChanged", resize);
  $("again").onclick = () => { t0 = 0; };
  let hiddenAt = 0;
  document.addEventListener("visibilitychange", () => {
    if (document.hidden) { cancelAnimationFrame(raf); hiddenAt = performance.now(); }
    else { if (t0) t0 += performance.now() - hiddenAt; raf = requestAnimationFrame(frame); }
  });
  raf = requestAnimationFrame(frame);
}
main().catch(e => { $("stat").textContent = "Не удалось запустить: " + e.message; });
